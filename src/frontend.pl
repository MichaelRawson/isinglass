% what the front ends share: conclusions, clausification, and definitions of symbols (see db.pl)
:- module(frontend, [
  conclusion/4,
  clausification/2,
  denied/2,
  argument_order/2,
  same_binders/3,
  component_type/2,
  definition_shape/5,
  definiendum/3,
  disjuncts/2,
  new_symbols/2,
  record_introduced/1
]).
:- use_module(library(lists)).
:- use_module(utils).
:- use_module(ops).
:- use_module(logic).
:- use_module(db).
:- use_module(ir).

% $false is the empty clause; else a clause-shaped statement is a clause if it is cnf, an input, or
% derived by clausal reasoning (Vampire prints clauses as fof too), and otherwise a formula
conclusion(_, _, '$false', C) :- !, C = clause([], []).
conclusion(Language, How, F, C) :-
  clausal(Language, How),
  \+ quantified_disjunct(How, F),
  formula_clause(F, C0), !,
  C = C0.
conclusion(_, _, F, formula(F)).

% a Skolemised formula (! [X] : C) | L stays a formula, as the δ formula of its parent is under the
% disjunction too, and only formulas are paired part by part (transform.pl)
quantified_disjunct(tactic(transform(skolem), _), (F | G)) :- \+ \+ ( subterm((F | G), Q), Q = '!'(_, _) ).

clausal(cnf, _).
clausal(Language, How) :- ( Language == fof ; Language == tff ), clausal_step(How).

clausal_step(input(_, _)).
clausal_step(define(_)).
clausal_step(tactic(_, _)).
clausal_step(todo(cnf_transformation, _)) :- !.
% an unknown rule from clauses only
clausal_step(todo(Rule, Parents)) :-
  atom(Rule),
  Parents \== [],
  each(member(P, Parents), step(P, clause(_, _), _)).

% clausification of a clause only reorders it, and the negated conjecture of an atom is denied
% directly, as is its preprocessing, so that these steps stay constructive; otherwise clausification
% and preprocessing are steps between formulas (transform.pl)
clausification(Parent, tactic(variant, [Parent])) :- step(Parent, clause(_, _), _), !.
clausification(Parent, tactic(deny, [Negated])) :- denied(Parent, Negated), !.
clausification(Parent, tactic(clausify, [Parent])).

% Name is the negated conjecture Negated, of an atom, or denies it
denied(Name, Negated) :-
  denial(Name, Negated),
  step(Negated, formula(~G), _),
  \+ connective(G, _).

denial(Name, Name) :- step(Name, _, negated_conjecture(_)), !.
denial(Name, Negated) :- step(Name, _, tactic(deny, [Negated])), !.
denial(Name, Negated) :- step(Name, formula(_), todo(_, [Parent])), denial(Parent, Negated).

% the binders of a definition, in the order of the arguments of its atom; the printed statement has its
% binders in the same order, as grouped binders commute
argument_order(D0, D) :-
  quantifier_prefix('!', D0, Bs0, (A <=> B)), Bs0 = [_|_], !,
  A =.. [_|Xs],
  maplist(binder_of(Bs0), Xs, Bs),
  quantify('!', Bs, (A <=> B), D).
argument_order(D, D).

binder_of(Bs, X, Y:S) :- member(Y:S, Bs), Y == X, !.

same_binders(F0, D, F) :-
  quantifier_prefix('!', D, Bs, _),
  length(Bs, N), N > 0,
  quantifier_prefix('!', N, F0, _, G), !,
  quantify('!', Bs, G, F).
same_binders(F, _, F).

% general splitting names a component C of a clause, over the variables Xs that it shares with the
% rest, by ![Xs] : (C <=> ~Symbol(Xs)): Symbol(Xs) is defined as the negation of the type of the clause
% C (ir:clause_type/2), so that a proof refutes ~~Symbol(Xs) as it does an AVATAR split
component_type(C, T) :-
  quantifier_prefix('!', C, Ys, G),
  disjuncts(G, Ls),
  clause_type(clause(Ys, Ls), T).

% Symbol(Xs) <=> Body, where the arguments of the atom are the variables Xs
definition_shape((A <=> B), Symbol, Xs, (A <=> B), transform(base)) :- definiendum(A, Symbol, Xs), !.
definition_shape((B <=> A), Symbol, Xs, (A <=> B), transform(base)) :- definiendum(A, Symbol, Xs), !.
% ...or one way: a disjunction of ~Symbol(Xs) and the disjuncts of Body, anywhere among them
definition_shape(F, Symbol, Xs, (A <=> B), transform(definition)) :-
  disjuncts(F, Ds),
  select(~A, Ds, Bs),
  definiendum(A, Symbol, Xs), !,
  disjunction(Bs, B).

disjuncts((F | G), Ds) :- !, disjuncts(F, Ds0), disjuncts(G, Ds1), append(Ds0, Ds1, Ds).
disjuncts(F, [F]).

definiendum(A, Symbol, Xs) :-
  nonvar(A),
  A =.. [Symbol|As],
  maplist(var, As),
  sort(As, Vs),
  sort(Xs, Vs),
  same_length(As, Vs).

new_symbols(Info, Symbols) :- findall(S, (member(I, Info), introduced_symbol(I, _, S)), Symbols).

record_introduced(Source) :-
  each(introduced_symbol(Source, Kind, Symbol), record(introduced(Symbol, Kind))).

introduced_symbol(new_symbols(Kind, Symbols), Kind, Symbol) :- member(Symbol, Symbols).
introduced_symbol(inference(_, Info, _), Kind, Symbol) :- member(I, Info), introduced_symbol(I, Kind, Symbol).
introduced_symbol(introduced(_, Info, _), Kind, Symbol) :- member(I, Info), introduced_symbol(I, Kind, Symbol).
