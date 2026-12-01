/*
IR back end: the IR itself (ir.pl), signature and steps, as s-expressions, one per line, for a
downstream reader such as Lean or Micromath to replay. Nothing is encoded: each step is printed as it
is. The format, version 1, is specified in DESIGN.md ("IR export"); a change that breaks a reader
bumps the version in the header.

  (isinglass-ir 1)
  (symbol Name (Params...) (ArgSorts...) Sort [Kind])
  (step Name Conclusion Justification)
  (end @Name)

'$VAR'(N) is #N, '$BOUND'(H) is ^H, and a step cited by a proof is @Name. Applications are flattened
into spines, and a λ is lam (of an eigenvariable) or assume (of a hypothesis).
*/
:- module(export_ir, [emit_ir/0]).
:- use_module(library(lists)).
:- use_module(utils).
:- use_module(ops).
:- op(200, yfx, @). % as exported by ops, which Trealla ignores
:- use_module(db).
:- use_module(ir).
:- use_module(printing).
:- set_prolog_flag(double_quotes, codes).

emit_ir :-
  each(ir_step(Name, _, todo(Record, _)), todo_step(Name, Record)),
  findall(Name, ir_step(Name, _, _), Names),
  final(Names, Final),
  final_step(Final),
  out(header),
  each(symbol(Symbol, Params, Args, Sort), out(symbol(Symbol, Params, Args, Sort))),
  each(ir_step(Name, Conclusion, Justification), out(step(Name, Conclusion, Justification))),
  out(end(Final)).

% a step not reconstructed is printed, but not silently; with the option complete (--complete), for a
% reader that cannot replay a partial proof, it is an error
todo_step(Name, Record) :-
  todo_rule(Record, Rule),
  (   option(complete)
  ->  named(_, Bare, Name),
      atomic_list_concat([Bare, ' (', Rule, ') is not reconstructed'], Message),
      throw(Message)
  ;   warn(['warning: ', Name, ' (', Rule, ') is not reconstructed'])
  ).

% the last step is the refutation, or the conjecture that cites it
final_step(Name) :- ir_step(Name, clause([], []), _), !.
final_step(Name) :- ir_step(Name, formula(_), conjecture(_, _, _)), !.
final_step(Name) :-
  named(_, Bare, Name),
  atomic_list_concat(['the last step ', Bare, ' is neither a refutation nor the conjecture'], Message),
  throw(Message).

header --> "(isinglass-ir 1)\n".

% the type parameters of a polymorphic symbol, Prolog variables, are numbered #0, #1, ...
symbol(Symbol, Params, Args, Sort) -->
  { numbered(Params, 0) },
  "(symbol ", word(Symbol), " (", exprs(Params), ") (", exprs(Args), ") ", expr(Sort),
  introduction(Symbol), ")\n".

numbered([], _).
numbered(['$VAR'(N)|Ps], N) :- N1 is N + 1, numbered(Ps, N1).

introduction(Symbol) --> { introduced(Symbol, Kind) }, !, " ", word(Kind).
introduction(_) --> [].

step(Name, Conclusion, Justification) -->
  "(step ", step_name(Name), " ", conclusion(Conclusion), " ", justification(Justification), ")\n".

end(Name) --> "(end ", cite(Name), ")\n".

% a step is printed by its prover's name, and a definition as $def:P
step_name(Name) --> { named(step, Bare, Name) }, !, word(Bare).
step_name(Name) --> word(Name).

cite(Name) --> "@", step_name(Name).

citations([]) --> [].
citations([Name|Names]) --> " ", cite(Name), citations(Names).

conclusion(clause(Bs, Ls)) --> "(clause (", binders(Bs), ") (", exprs(Ls), "))".
conclusion(formula(F)) --> "(formula ", expr(F), ")".

justification(input(Role, Source)) --> "(input ", word(Role), " ", source(Source), ")".
justification(negated_conjecture(Conjecture)) --> "(negated_conjecture ", cite(Conjecture), ")".
justification(conjecture(Source, Negated, Refutation)) -->
  "(conjecture ", source(Source), " ", cite(Negated), " ", cite(Refutation), ")".
justification(definition(Symbol, Bs, Body)) -->
  "(definition ", word(Symbol), " (", binders(Bs), ") ", expr(Body), ")".
justification(skolem_def(Symbol, Bs, F)) -->
  "(skolem_def ", word(Symbol), " (", binders(Bs), ") ", expr(F), ")".
justification(proof(M)) --> "(proof ", expr(M), ")".
justification(todo(Record, Parents)) --> { todo_rule(Record, Rule) }, "(todo ", word(Rule), citations(Parents), ")".

source(Source) --> { atom(Source), named(input, Bare, Source) }, !, word(Bare).
source(Source) --> expr(Source).

binders([]) --> [].
binders([B|Bs]) --> binder(B), more_binders(Bs).

more_binders([]) --> [].
more_binders([B|Bs]) --> " ", binder(B), more_binders(Bs).

binder(X:S) --> "(", expr(X), " ", expr(S), ")".

% sorts, terms, formulas and proofs alike: the IR is ground, so a Prolog variable is a bug
expr(X) --> { var(X), throw('the IR is not ground') }.
expr('$VAR'(N)) --> !, "#", number(N).
expr('$BOUND'(H)) --> !, "^", number(H).
expr('$lam'(X, T, M)) --> !, lambda(T, X, M).
expr(M @ N) --> !, { spine(M @ N, F, As) }, "(", expr(F), arguments(As), ")".
expr(Binding) --> { compound(Binding), Binding =.. [B, X:S, F], binding(B, Cs) }, !,
  "(", codes(Cs), " ", expr(X), " ", expr(S), " ", expr(F), ")".
expr(T) --> { compound(T) }, !, { T =.. [F|As], length(As, N) }, "(", functor_name(F/N), arguments(As), ")".
expr(N) --> { number(N) }, !, number(N).
expr(Name) --> { named_step(Name) }, !, cite(Name).
expr(A) --> word(A).

% a λ binds an eigenvariable of a sort, or a hypothesis of a formula, which may be left to infer
lambda('$inferred', X, M) --> !, "(assume ", expr(X), " ", expr(M), ")".
lambda('$proof'(F), X, M) --> !, "(assume ", expr(X), " ", expr(F), " ", expr(M), ")".
lambda(S, X, M) --> "(lam ", expr(X), " ", expr(S), " ", expr(M), ")".

% the quantifiers, and a rewrite's motive, each with one binder
binding(!, "!").
binding(?, "?").
binding('$abs', "$abs").

% connectives and equality are printed as bare keywords, which no symbol is, as one that is not a word
% is quoted
functor_name(F/N) --> { keyword(F/N, Cs) }, !, codes(Cs).
functor_name(F/_) --> word(F).

keyword((~)/1, "~").
keyword(('|')/2, "|").
keyword((&)/2, "&").
keyword((=>)/2, "=>").
keyword((<=>)/2, "<=>").
keyword('$='/3, "=").

arguments([]) --> [].
arguments([A|As]) --> " ", expr(A), arguments(As).

exprs([]) --> [].
exprs([A|As]) --> expr(A), arguments(As).

% a name is bare if it can be, else quoted with \" and \\; bare and quoted words are the same string
word(A) --> { atom_codes(A, Cs), Cs = [_|_], bare(Cs) }, !, codes(Cs).
word(A) --> { atom_codes(A, Cs) }, "\"", quoted(Cs), "\"".

bare([]).
bare([C|Cs]) :- bare_code(C), bare(Cs).

bare_code(C) :- C >= 0'a, C =< 0'z, !.
bare_code(C) :- C >= 0'A, C =< 0'Z, !.
bare_code(C) :- C >= 0'0, C =< 0'9, !.
bare_code(C) :- memberchk(C, "_$.:/+-").

quoted([]) --> [].
quoted([C|Cs]) --> ( { memberchk(C, "\"\\") } -> "\\", [C] ; [C] ), quoted(Cs).
