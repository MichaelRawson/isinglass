/*
E front end: interpret the TSTP statements of eprover --proof-object=3 as step/3 facts

At this level every clausal inference is a statement of its own, but some steps between formulas are
nested, inference(distribute, _, [inference(fof_nnf, _, [c_0_3])]), and the formulas between them are
not printed. So a step is read as its Rules, the last first, and the parents: the innermost one, and
then the definitions that apply_def applies.
*/
:- module(eprover, [load_eprover/1]).
:- use_module(library(lists)).
:- use_module(utils).
:- use_module(ops).
:- use_module(logic).
:- use_module(db).
:- use_module(signature).
:- use_module(ir).
:- use_module(frontend).

load_eprover(Statements) :-
  each(member(annotated(_, _, type, Type, _), Statements), declare(Type)),
  each(member(Statement, Statements), load_statement(Statement)).

load_statement(annotated(_, _, type, _, _)) :- !.
load_statement(annotated(Language0, Name, Role, Formula0, Source)) :-
  clause_language(Language0, Formula0, Language, Formula1),
  typed([], Formula1, Formula2),
  record_source(Source),
  definition_statement(Source, Name, Formula2, Formula),
  how(Role, Source, Name, Formula, How),
  conclusion(Language, How, Formula, Conclusion),
  record(step(Name, Conclusion, How)).

% the variables of a cnf clause are free, and individuals; tcf is a typed clause, with binders
clause_language(cnf, F0, cnf, F) :- !,
  term_variables(F0, Vs),
  maplist(individual, Vs, Bs),
  quantify('!', Bs, F0, F).
clause_language(tcf, F, cnf, F) :- !.
clause_language(Language, F, Language, F).

individual(X, X:'$i').

% the symbols introduced by a statement, at any depth of its source
record_source(Source) :-
  record_introduced(Source),
  ( Source = inference(_, _, Parents) -> each(member(P, Parents), record_source(P)) ; true ).

% the Rules of nested inferences, the last first, the innermost parents, and the Definitions applied
nested(inference(Rule, _, [Parent|Others]), [Rule|Rules], Parents, Definitions) :-
  nested(Parent, Rules, Parents, Definitions0), !,
  append(Definitions0, Others, Definitions).
nested(inference(Rule, _, [Parent, Definition]), [apply_def], [Parent], [Definition]) :- Rule == apply_def, !.
nested(inference(Rule, _, Parents), [Rule], Parents, []).

how(conjecture, file(_, Input), _, _, conjecture(Input)) :- !.
how(Role, file(_, Input), _, _, input(Role, Input)) :- !.
how(_, introduced(definition, Info, _), Name, F, tactic(Tactic, [Parent])) :-
  new_symbols(Info, [Symbol]),
  predicate_definition(F, Symbol, _, Tactic), !,
  reordered_name(Name, Reordered),
  ( step(Reordered, _, _) -> Parent = Reordered ; definition_name(Symbol, Parent) ).
how(_, Parent, _, _, tactic(Tactic, [Parent])) :-
  atom(Parent),
  named(step, _, Parent), !,
  ( step(Parent, clause(_, _), _) -> Tactic = variant ; Tactic = transform(base) ).
how(_, inference(assume_negation, _, [Conjecture]), _, _, negated_conjecture(Conjecture)) :- atom(Conjecture), !.
how(_, Source, Name, F, How) :-
  nested(Source, Rules, Parents, Definitions), !,
  inferred(Rules, Parents, Definitions, Name, F, How).
how(_, Source, _, _, todo(Source, [])).

% folding predicate definitions: in a clause, they name the components that they replace; in a formula,
% which may first be one direction of a definition, as a step of its own
inferred(Rules, [Parent], Definitions, Name, F, How) :-
  Definitions = [_|_], !,
  folded(Rules, Parent, Definitions, Name, F, How).
inferred([Rule], Parents, [], _, _, tactic(Tactic, Parents1)) :-
  clausal_rule(Rule, Tactic), !,
  clausal_parents(Rule, Parents, Parents1).
inferred([split_conjunct], [Parent0], [], _, _, How) :- !,
  undistributed(Parent0, Parent),
  clausification(Parent, How).
inferred([split_equiv], [Parent], [], _, F, tactic(Tactic, [Parent])) :- !, split_tactic(F, Tactic).
inferred([skolemize], [Parent], [], _, _, tactic(transform(skolem), [Parent])) :- !.
% preprocessing that ends in the negation of an atomic conjecture stays constructive, as does that of
% a clause into a clause (see vampire.pl)
inferred(Rules, [Parent], [], _, ~A, tactic(deny, [Negated])) :-
  transformation(Rules, _),
  \+ connective(A, _),
  denied(Parent, Negated), !.
inferred(Rules, [Parent], [], _, F, tactic(variant, [Parent])) :-
  transformation(Rules, _),
  step(Parent, clause(_, _), _),
  formula_clause(F, _), !.
inferred(Rules, [Parent], [], _, _, tactic(transform(Mode), [Parent])) :- transformation(Rules, Mode), !.
inferred([Rule|_], Parents, Definitions, _, _, todo(Rule, Parents1)) :- append(Parents, Definitions, Parents1).

folded(Rules, Parent, Definitions, _, _, tactic(components, [Parent|Definitions])) :-
  each(member(R, Rules), R == apply_def),
  step(Parent, clause(_, _), _), !.
% simplification first is not a step of its own, as E does not print its result: folding forgets it. It
% must not where there was none, as half a definition P => F, unfolded, is F => F, which is $true
folded(Rules, Parent, Definitions, _, _, tactic(transform(fold(Mode)), [Parent|Definitions])) :-
  each(member(R, Rules), ( R == apply_def ; R == fof_simplification )), !,
  ( memberchk(fof_simplification, Rules) -> Mode = simplify ; Mode = base ).
folded(Rules, Parent, Definitions, Name, F, tactic(transform(fold(base)), [Middle|Definitions])) :-
  append(Applied, [split_equiv], Rules),
  each(member(R, Applied), R == apply_def),
  step(Parent, formula(D), _),
  direction(D, F, G), !,
  atom_concat(Name, '_split', Middle),
  record(step(Middle, formula(G), tactic(transform(definition), [Parent]))).
folded(_, Parent, Definitions, _, _, todo(apply_def, [Parent|Definitions])).

% the half G of the definition D that the conclusion F is, before folding: the same way round
direction(D, F, G) :-
  quantifier_prefix('!', D, Bs, (A <=> B)),
  quantifier_prefix('!', F, _, (L => R)),
  ( \+ \+ A = L -> H = (A => B) ; \+ \+ A = R -> H = (B => A) ),
  quantify('!', Bs, H, G).

split_tactic(F, clausify) :- formula_clause(F, _), !.
split_tactic(_, transform(definition)).

% distribution and the outward shift of quantifiers are not done: a clause is clausified from the
% formula before them, which is universal (Skolemised)
undistributed(Name, Parent) :- step(Name, _, tactic(transform(Mode), [P])), skipped(Mode), !, undistributed(P, Parent).
undistributed(Name, Name).

skipped(distribute).
skipped(shift).

% the Mode of nested transformations between formulas, the strongest of them
transformation(Rules, Mode) :-
  each(member(R, Rules), mode(R, _)),
  (   memberchk(distribute, Rules) -> Mode = distribute
  ;   memberchk(shift_quantors, Rules) -> Mode = shift
  ;   memberchk(fof_nnf, Rules) -> Mode = nnf
  ;   memberchk(fof_simplification, Rules) -> Mode = simplify
  ;   Mode = base
  ).

mode(variable_rename, base).
mode(fof_simplification, simplify).
mode(fof_nnf, nnf).
mode(shift_quantors, shift).
mode(distribute, distribute).

% E's predicates are equations p = $true, so its paramodulation and rewriting are also resolution
clausal_rule(spm, first([resolve, paramodulate])).
clausal_rule(pm, first([resolve, paramodulate])).
clausal_rule(rw, first([resolve, paramodulate])).
clausal_rule(sr, first([resolve, paramodulate])).
clausal_rule(csr, resolve).
clausal_rule(ef, first([variant, equality_factor])).
clausal_rule(er, variant).
clausal_rule(cn, variant).
clausal_rule(condense, variant).
clausal_rule(cdclpropres, rup).
clausal_rule(ar, ac).

clausal_parents(Rule, [P], [P, P]) :- clausal_rule(Rule, Tactic), ( Tactic = resolve ; Tactic = first([resolve|_]) ), !.
clausal_parents(_, Ps, Ps).

% E defines a predicate as P <=> F, or ~P <=> F for a component F of a clause (see
% general splitting in vampire.pl). The definition itself is recorded first, with its binders in the
% order of the arguments; E's order is kept in its statements, so where they differ, the definition
% is restated in E's order, as a step of its own
definition_statement(introduced(definition, Info, _), Name, F, F) :-
  new_symbols(Info, [Symbol]),
  predicate_definition(F, Symbol, Definition0, _), !,
  argument_order(Definition0, Definition),
  definition_name(Symbol, Defined),
  record(step(Defined, formula(Definition), define(Symbol))),
  reordered(Name, Defined, Definition0, Definition).
definition_statement(_, _, F, F).

reordered(_, _, D0, D) :- D0 == D, !.
reordered(Name, Defined, D0, _) :-
  reordered_name(Name, Reordered),
  record(step(Reordered, formula(D0), tactic(transform(order), [Defined]))).

reordered_name(Name, Reordered) :- atom_concat(Name, '_order', Reordered).

predicate_definition(F, Symbol, D, transform(nnf)) :-
  quantifier_prefix('!', F, Bs, (~A <=> C)), !,
  binder_variables(Bs, Xs),
  definiendum(A, Symbol, Xs),
  component_type(C, T),
  quantify('!', Bs, (A <=> ~T), D).
predicate_definition(F0, Symbol, D, Tactic) :-
  quantifier_prefix('!', F0, Bs, F),
  binder_variables(Bs, Xs),
  definition_shape(F, Symbol, Xs, D0, Tactic),
  quantify('!', Bs, D0, D).
