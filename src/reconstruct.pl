/*
Reconstruct steps into ir_step/3 facts (ir.pl) by searching for proof terms. A tactic is given
hypotheses Hs, X-T for X : T, that refute the conclusion, and builds a term of type ⊥, abstracted
over them. The conclusion is made rigid by numbering its variables, and each premise is a fresh
instance (db.pl), so unification with it and backtracking are the search. Binders are Prolog
variables until closing (close.pl). The tactics for steps between formulas are in transform.pl.
*/
:- module(reconstruct, [reconstruct/0]).
:- use_module(library(lists)).
:- use_module(library(pairs)).
:- use_module(utils).
:- use_module(library(assoc)).
:- use_module(ops).
:- op(200, yfx, @). % as exported by ops, which Trealla ignores
:- use_module(logic).
:- use_module(db).
:- use_module(signature).
:- use_module(rup).
:- use_module(close).
:- use_module(matching).
:- use_module(transform).
:- use_module(ir).

% reconstruct everything required for the last refutation, and then the conjecture, if any
reconstruct :-
  findall(Name, step(Name, clause([], []), _), Refutations),
  ( final(Refutations, Refutation) -> true ; throw(no_refutation) ),
  prove(Refutation),
  findall(Name-Source, step(Name, _, conjecture(Source)), Conjectures),
  conjecture(Conjectures, Refutation).

% the conjecture G holds by refuting its negation, a hypothesis ~G: the last step, and the only
% classical one (but for clausification), as the refutation is in minimal logic with abstract ⊥
conjecture([], _).
conjecture([Conjecture-Source], Refutation) :-
  step(Negated, _, negated_conjecture(Conjecture)), !,
  prove(Negated),
  step(Conjecture, formula(G), _),
  rigid(formula(G), _),
  record(ir_step(Conjecture, formula(G), conjecture(Source, Negated, Refutation))).
% ...else the proof is partial, ending at $false, as when there is no conjecture
conjecture(Conjectures, _) :-
  warn(['warning: expected one conjecture and its negation, not ', Conjectures, ', so the proof ends at $false']).

prove(Name) :- ir_step(Name, _, _), !.
prove(Name) :-
  step(Name, Conclusion, How),
  rigid(Conclusion, Fresh),
  justify(How, Name, Conclusion, Fresh, Justification),
  record(ir_step(Name, Conclusion, Justification)).

prove_cited(Name) :- prove(Name), !.
prove_cited(Name) :- warn(['warning: ', Name, ' is cited by a todo step, but not proved']).

% number the variables of a clause, in binder order; Fresh is the next index
% the bound variables of a formula are named canonically (see logic.pl), and any others numbered
rigid(clause(Bs, _), Fresh) :- binder_variables(Bs, Xs), number_vars(Xs, 0, Fresh).
rigid(formula(F), Fresh) :- canonical(F, _), term_variables(F, Vs), number_vars(Vs, 0, Fresh).

justify(input(Role, Source), _, _, _, input(Role, Source)).
justify(negated_conjecture(Conjecture), _, _, _, negated_conjecture(Conjecture)).
justify(define(Symbol), _, Conclusion, _, Justification) :-
  (   defining(Symbol, Conclusion, Bs, Body)
  ->  definitions_first(Body),
      Justification = definition(Symbol, Bs, Body)
  ;   warn(['warning: ', Symbol, ' is not defined by ', Conclusion]),
      Justification = todo(esa(definition, [Symbol]), [])
  ).
% a todo step is partial anyway, so a parent that cannot be proved (e.g. the conjecture) is only warned about
justify(todo(Record, Parents), _, _, _, todo(Record, Parents)) :- maplist(prove_cited, Parents).
justify(tactic(Tactic, Parents), Name, Conclusion, Fresh, Justification) :-
  maplist(prove, Parents),
  splits_first(Conclusion),
  traced(Name, Tactic),
  search(Tactic, Parents, Conclusion, Fresh, Justification).

% with the trace option, the step Name is printed to stderr as its search starts (after its parents),
% so that a slow step is the last one printed
traced(Name, Tactic) :- ( option(trace) -> warn([Name, ' ', Tactic]), flush_output(user_error) ; true ).

% the tactic finds a term of type ⊥ from hypotheses that refute the conclusion
search(Tactic, Parents, Conclusion, Fresh, proof(M)) :-
  refutation(Conclusion, Hs, Body, M),
  once(call(Tactic, Fresh, Hs, Parents, Body)), !,
  close_term(M).
% ...or it fails, and the step is left to do
search(Tactic, Parents, Conclusion, _, todo(Tactic, Parents)) :-
  warn(['warning: ', Tactic, ' failed to reconstruct ', Conclusion]).

% a hypothesis V : ~L for each literal L
hypotheses([], []).
hypotheses([L|Ls], [_-(~L)|Hs]) :- hypotheses(Ls, Hs).

% M proves the conclusion, given Body : ⊥ from the hypotheses Hs: a clause is abstracted over its
% eigenvariables and the hypotheses for its literals, and a formula F is proved classically, from ~F
refutation(clause(Bs, Ls), Hs, Body, M) :-
  hypotheses(Ls, Hs),
  binders(Bs, Hs, Binders),
  lambdas(Binders, Body, M).
refutation(formula(F), [H-(~F)], Body, '$dne' @ '$lam'(H, '$proof'(~F), Body)).

% a definition cites no steps, so those of the function symbols in T come first, by name
definitions_first(T) :- each(( subterm(T, U), functor(U, F, _), step(Name, _, define(F)) ), prove(Name)).

% so do the definitions of the split literals of a clause, which a step need not cite (sat_conversion)
splits_first(clause(_, Ls)) :- each(( member(L, Ls), atom_of(L, A), atom(A), split(A, _), step(Name, _, define(A)) ), prove(Name)).
splits_first(formula(_)).

atom_of(~A, A) :- !.
atom_of(A, A).

% a function definition Symbol(Xs) = Body, either way round: Bs are the binders of Xs, in order
defining(Symbol, clause(Cs, ['$='(_, A, B)]), Bs, Body) :-
  ( A =.. [Symbol|Xs], Body = B ; B =.. [Symbol|Xs], Body = A ), !,
  maplist(argument_binder(Cs), Xs, Bs).
% ...or a predicate definition ![Cs] : (Symbol(Xs) <=> Body), whose binders become eigenvariables
defining(Symbol, formula(F), Bs, Body) :-
  quantifier_prefix('!', F, Cs0, D0),
  eigenvariable_binders(Cs0, D0, 0, Cs, D),
  D = (A <=> Body),
  A =.. [Symbol|Xs],
  maplist(argument_binder(Cs), Xs, Bs).

% each binder's variable becomes an eigenvariable in the body, and in the sorts of later binders (TF1)
eigenvariable_binders([], D, _, [], D).
eigenvariable_binders([X:S|Bs0], D0, N, ['$VAR'(N):S|Cs], D) :-
  substitute(X, '$VAR'(N), Bs0-D0, Bs-D1),
  N1 is N + 1,
  eigenvariable_binders(Bs, D1, N1, Cs, D).

argument_binder(Cs, X, X:S) :- member(Y:S, Cs), Y == X, !.

% binders X-T: eigenvariables X-Sort for the clause's binders Bs, then the hypotheses Hs
binders(Bs, Hs, Binders) :-
  maplist(eigenvariable, Bs, Is),
  maplist(hypothesis_binder, Hs, Ps),
  append(Is, Ps, Binders).

eigenvariable(X:S, X-S).

hypothesis_binder(X-F, X-'$proof'(F)).

% a fresh instance of a premise clause, with variables Ts
premise(Name, Ts, Ls) :- step(Name, clause(Bs, Ls), _), binder_variables(Bs, Ts).

% M is the instance of a premise (or a hypothesis) P for the terms Ts, applied to the proofs Ms
instance(P, Ts, Ms, M) :- append(Ts, Ms, As), curried(P, As, M).

/********************************************************************************
 * search procedures: tactic(Fresh, Hypotheses, Parents, M)
 * Fresh is the next available '$VAR' index, for eigenvariables
 ********************************************************************************/

% the conclusion is an instance of the premise, modulo symmetry, factoring and duplicates
variant(_, Hs, [Premise], M) :-
  premise(Premise, Ts, Ls),
  first_fail(matches(Hs), matches_count(Hs), Ls, Ms),
  instance(Premise, Ts, Ms, M).

% the conclusion ~A denies the negated conjecture ~A, a hypothesis, modulo symmetry
deny(_, [H-(~(~A))], [Negated], H @ M) :-
  step(Negated, formula(~G), _),
  denied(G, Negated, A, M).

denied(G, Negated, A, Negated) :- unify_with_occurs_check(G, A).
denied(G, Negated, A, M) :- flip(G, F), unify_with_occurs_check(F, A), flipped(A, Negated, M).

% resolution: literals of the major premise are in the conclusion, or refuted by an instance of a minor;
% with several minors, they are units (unit-resulting resolution, but for split literals)
resolve(_, Hs, Premises, M) :-
  select(Major, Premises, Minors),
  premise(Major, Ts, Ks),
  first_fail(resolve_literal(Hs, Minors), resolve_count(Hs, Minors), Ks, Ms),
  instance(Major, Ts, Ms, M).

resolve_literal(Hs, _, K, M) :- matches(Hs, K, M).
resolve_literal(Hs, Minors, K, '$lam'(X, '$proof'(K), M)) :-
  member(Minor, Minors),
  premise(Minor, Ts, Ls),
  ( Minors = [_] -> true ; unit(Ls) ),
  first_fail(matches([X-K|Hs]), matches_count([X-K|Hs]), Ls, Ms),
  instance(Minor, Ts, Ms, M).

% the candidates for a literal K of the major: the hypotheses that refute it, and the minors with a
% literal that it refutes
resolve_count(Hs, Minors, K, N) :-
  matches_count(Hs, K, N0),
  findall(Minor, ( member(Minor, Minors), premise(Minor, _, Ls), member(L, Ls), \+ \+ refutes(K, _, L, _) ), Ns),
  length(Ns, N1),
  N is N0 + N1.

matches_count(Hs, L, N) :- findall(M, matches(Hs, L, M), Ms), length(Ms, N).

% each literal K of Ks is refuted as M by call(Refute, K, M), most constrained first: the one with the
% fewest candidates, call(Count, K, N), whose bindings then constrain the rest (first-fail, as in
% constraint solving). In order, a wide clause of interchangeable literals is searched exponentially:
% in SYO613-1, ~eq(f(Xi), a0) for 12 variables Xi, fixed only by a chain of ~le(s(Xi), Xj) after them
first_fail(Refute, Count, Ks, Ms) :-
  pairs_keys_values(Pairs, Ks, Ms),
  first_failed(Pairs, Refute, Count).

first_failed([], _, _) :- !.
first_failed([K-M], Refute, _) :- !, call(Refute, K, M).
first_failed(Pairs, Refute, Count) :-
  most_constrained(Pairs, Count, K-M, Rest),
  call(Refute, K, M),
  first_failed(Rest, Refute, Count).

% the pair with the fewest candidates, the first of them, and the Rest in order; one with none fails,
% and one with a single candidate is taken at once, without counting the others
most_constrained([K-M|Ps], Count, Best, Rest) :-
  call(Count, K, N),
  N > 0,
  most_constrained(Ps, Count, N-(K-M), [], Best, Rest).

most_constrained(Ps, _, 1-P, Seen, P, Rest) :- !, reverse(Seen, Seen1), append(Seen1, Ps, Rest).
most_constrained([], _, _-P, Seen, P, Rest) :- reverse(Seen, Rest).
most_constrained([Q|Qs], Count, N0-P0, Seen, Best, Rest) :-
  Q = K-_,
  call(Count, K, N),
  N > 0,
  (   N < N0
  ->  most_constrained(Qs, Count, N-Q, [P0|Seen], Best, Rest)
  ;   most_constrained(Qs, Count, N0-P0, [Q|Seen], Best, Rest)
  ).

% a unit clause, but for AVATAR's split literals, which are in the conclusion
unit(Ls) :- included_excluded(avatar_literal, Ls, _, [_]).

avatar_literal(L) :- atom_of(L, A), atom(A), split(A, _), !.

% the first tactic of Tactics that succeeds
first(Tactics, Fresh, Hs, Parents, M) :- member(Tactic, Tactics), call(Tactic, Fresh, Hs, Parents, M), !.

% the hypotheses Hs with the defined atoms of their literals unfolded (see ir.pl), where the body is a
% literal: Inner then refutes the conclusion as if it were stated with the bodies, from its first parent.
% Only the symbols of the cited definitions are unfolded, as the parent states any others as they are
defined(Inner, Fresh, Hs, [Parent|Parents], M) :-
  findall(P, ( member(Name, [Parent|Parents]), cited_definition(Name, P) ), Ps),
  unfolded_hypotheses(Ps, Hs, Hs1, M, M1),
  call(Inner, Fresh, Hs1, [Parent], M1).

% the step Name defines P, or is a printed definition of P, which follows from its definition
cited_definition(Name, P) :- step(Name, _, define(P)), !.
cited_definition(Name, P) :- step(Name, _, tactic(_, [Definition])), step(Definition, _, define(P)).

% M binds the hypotheses Hs1 and then is M1
unfolded_hypotheses(_, [], [], M, M).
unfolded_hypotheses(Ps, [H0|Hs0], [H|Hs], M, M1) :-
  unfolded_hypothesis(Ps, H0, H, M, M0),
  unfolded_hypotheses(Ps, Hs0, Hs, M0, M1).

% X : ~L is Y : ~L1, where L1 is the literal L with its atom, of a symbol of Ps, unfolded, by a redex
% that states the unfolded type; a hypothesis ~~~C is ~C, refuting C, by one more redex
unfolded_hypothesis(Ps, X-(~L), H, M, M1) :-
  unfolded_literal(Ps, L, L1), !,
  (   L1 = ~(~C)
  ->  H = Y-(~C),
      triple_negation(X, C, Y, M, M1)
  ;   H = Y-(~L1),
      M = '$lam'(Y, '$proof'(~L1), M1) @ X
  ).
unfolded_hypothesis(_, H, H, M, M).

unfolded_literal(Ps, ~A, ~B) :- !, unfolded_atom(Ps, A, B).
unfolded_literal(Ps, A, B) :- unfolded_atom(Ps, A, B).

unfolded_atom(Ps, A, B) :- functor(A, P, _), memberchk(P, Ps), defined_atom(A, B), literal(B).

% X : ~~~C is Y : ~C, by two redexes
triple_negation(X, C, Y, '$lam'(Z, '$proof'(~(~(~C))), '$lam'(Y, '$proof'(~C), M) @ '$lam'(W, '$proof'(C), Z @ '$lam'(N, '$proof'(~C), N @ W))) @ X, M).

% general splitting: a hypothesis ~~P(ts), where P is the symbol of a cited definition, defined as the
% negation of the type of a component clause, is refuted by proving the component, with hypotheses for
% its literals; then the conclusion is a variant of the parent clause. The hypothesis is kept, as the
% parent may have a literal ~P(ts) too, from a component split before (SYN067-1)
components(Fresh, Hs0, [Parent|Definitions], M) :-
  findall(P, ( member(Definition, Definitions), cited_definition(Definition, P) ), Ps),
  component_hypotheses(Hs0, Ps, Fresh, Hs, M, M1),
  variant(_, Hs, [Parent], M1).

component_hypotheses([], _, _, [], M, M).
component_hypotheses([X-(~(~A))|Hs0], Ps, Fresh0, [X-(~(~A))|Hs], M, M1) :-
  functor(A, P, _),
  memberchk(P, Ps),
  defined_atom(A, ~T),
  typed_clause(T, Clause), !,
  triple_negation(X, T, Y, M, Y @ Intro),
  clause_intro(Clause, Fresh0, Fresh, Hs1, Hs, M0, Intro),
  component_hypotheses(Hs0, Ps, Fresh, Hs1, M0, M1).
component_hypotheses([H|Hs0], Ps, Fresh, [H|Hs], M, M1) :- component_hypotheses(Hs0, Ps, Fresh, Hs, M, M1).


% the conclusion is a ground tautology of equality: the hypotheses ~~A for its negative literals give
% facts A, whose equations are completed into rewrite rules (rigid variables are constants); then, with
% every literal in normal form, a fact is refuted by a hypothesis, or a positive literal is reflexive
tautology(Fresh, Hs, _, M) :-
  included_excluded(fact_hypothesis, Hs, Gs, Ns0),
  foldl(fact, Gs, Facts0, M, M0),
  included_excluded(equation_fact, Facts0, Equations, Facts1),
  completed(Fresh, Equations, [], Rules, M0, M1),
  normalised_all(Fresh, Rules, Facts1, Facts, M1, M2),
  normalised_all(Fresh, Rules, Ns0, Ns, M2, M3),
  closed(Ns, Facts, M3).

fact_hypothesis(_-(~(~A))) :- \+ connective(A, _).

fact(X-(~(~A)), E-A, X @ '$lam'(E, '$proof'(A), M), M).

equation_fact(_-'$='(_, _, _)).

closed(Ns, _, N @ '$refl') :- member(N-(~'$='(_, T, U)), Ns), T == U.
closed(Ns, Facts, M) :- member(E-A, Facts), matches(Ns, A, R), applied(R, E, M).

% ground completion: each equation E : S = T, in normal form, is a rule from the greater side to the
% smaller, and the rules that it rewrites are completed again
completed(_, [], Rules, Rules, M, M).
completed(Fresh, [Equation0|Equations], Rules0, Rules, M, M1) :-
  normalised(Fresh, Rules0, Equation0, E-'$='(S, A, B), M, M0),
  (   A == B
  ->  completed(Fresh, Equations, Rules0, Rules, M0, M1)
  ;   rule(E, S, A, B, Rule),
      Rule = _-'$='(_, L, _),
      included_excluded(reducible(L), Rules0, Reducible, Irreducible),
      append(Reducible, Equations, Equations1),
      completed(Fresh, Equations1, [Rule|Irreducible], Rules, M0, M1)
  ).

rule(E, S, A, B, E-'$='(S, A, B)) :- smaller(B, A), !.
rule(E, S, A, B, '$sym' @ E-'$='(S, B, A)).

% terms are ordered by size, then in the standard order: a total order, closed under contexts
smaller(T, U) :- term_size(T, N), term_size(U, K), N-T @< K-U.

reducible(L, _-'$='(_, A, B)) :- ( occurs(L, A) ; occurs(L, B) ), !.

normalised_all(_, _, [], [], M, M).
normalised_all(Fresh, Rules, [H0|Hs0], [H|Hs], M, M1) :-
  normalised(Fresh, Rules, H0, H, M, M0),
  normalised_all(Fresh, Rules, Hs0, Hs, M0, M1).

% X : T is Y : T1, in normal form: each rule E : L = R rewrites every occurrence of L, by a redex
normalised(Fresh, Rules, X-T, H, M, M1) :-
  member(E-'$='(S, L, R), Rules),
  occurs(L, T), !,
  replaced(Fresh, E-'$='(S, L, R), X-T, H0, M, M0),
  normalised(Fresh, Rules, H0, H, M0, M1).
normalised(_, _, H, H, M, M).

% X : T is Y : T1, with every occurrence of L in T rewritten to R by E : L = R
replaced(Fresh, E-'$='(S, L, R), X-T, Y-T1, '$lam'(Y, '$proof'(T1), M) @ Rw, M) :-
  substitute(L, '$VAR'(Fresh), T, Motive),
  substitute(L, R, T, T1),
  curried('$rewrite', ['$abs'('$VAR'(Fresh):S, Motive), E, X], Rw).

% reasoning modulo AC: the conclusion is a variant of the premise without its inequalities S != T whose
% sides are the same up to the Laws, unit premises that state commutativity and associativity
ac(Fresh, Hs, [Premise|Laws], M) :-
  premise(Premise, Ts, Ks),
  foldl(ac_literal(Fresh, Laws), Ks, Ms, [], Others),
  pairs_keys_values(Others, Ls, Ns),
  first_fail(matches(Hs), matches_count(Hs), Ls, Ns),
  instance(Premise, Ts, Ms, M).

ac_literal(Fresh, Laws, K, '$lam'(X, '$proof'(K), M), Others, Others) :-
  K = ~'$='(_, _, _),
  ac_refuted(Fresh, Laws, X-K, M), !.
ac_literal(_, _, K, M, Others, [K-M|Others]).

% M refutes X : S != T by rewriting both sides to a normal form, innermost first: products nested to
% the right, with the factors in the standard order. There is no search, and the variables of the
% premise are constants here, so this does not depend on how they are instantiated later
ac_refuted(Fresh, Laws, X-K, M) :-
  inner_subterm(K, U),
  ac_rewrites(Laws, U, Rewrites), !,
  foldl(ac_rewritten(Fresh, Laws), Rewrites, (X-K)/M, H/M1),
  ac_refuted(Fresh, Laws, H, M1).
ac_refuted(_, _, X-(~'$='(_, S, T)), X @ '$refl') :- S == T.

inner_subterm(T, S) :- compound(T), T =.. [_|Ts], member(U, Ts), inner_subterm(U, S).
inner_subterm(T, T) :- compound(T).

% U, whose arguments are in normal form, is brought nearer to it by the Rewrites L-R, in order, each an
% instance of a law: (A B) C to A (B C)
ac_rewrites(Laws, U, [U-V]) :-
  U =.. [F, P, C],
  product(P, F, A, B),
  nested(F, A, B, C, _, V),
  law(Laws, U-V, _, _, _).
% ...A (B C) to (A B) C to (B A) C to B (A C), if B @< A
ac_rewrites(Laws, U, Rewrites) :-
  U =.. [F, A, P],
  product(P, F, B, C),
  nested(F, A, B, C, V, _),
  law(Laws, U-V, _, _, _), !,
  B @< A,
  nested(F, B, A, C, W, R),
  W =.. [F, BA, _],
  V =.. [F, AB, _],
  law(Laws, AB-BA, _, _, _),
  Rewrites = [U-V, AB-BA, W-R].
% ...or A B to B A, if B @< A, and B is not a product to be kept on the right, as above
ac_rewrites(Laws, U, [U-V]) :-
  U =.. [F, A, B],
  B @< A,
  V =.. [F, B, A],
  law(Laws, U-V, _, _, _).

product(P, F, A, B) :- nonvar(P), P =.. [F, A, B].

% L is (A B) C, and R is A (B C)
nested(F, A, B, C, L, R) :- AB =.. [F, A, B], L =.. [F, AB, C], BC =.. [F, B, C], R =.. [F, A, BC].

% L = R is an instance of a law, either way round: M1 : ⊥, given E : L = R, is M
law(Laws, L-R, E-'$='(S, L, R), M, M1) :-
  member(Law, Laws),
  premise(Law, Ts, [Eq]),
  orientation(Eq, X, S, L0, R0, E),
  subsumes_term(L0-R0, L-R),
  L0-R0 = L-R, !,
  instance(Law, Ts, ['$lam'(X, '$proof'(Eq), M1)], M).

ac_rewritten(Fresh, Laws, LR, H0/M, H/M2) :-
  law(Laws, LR, Equation, M, M1),
  replaced(Fresh, Equation, H0, H, M1, M2).

% paramodulation: literals of the Into premise are either in the conclusion, or rewritten by an
% equation of (an instance of) the From premise, the rest of which is in the conclusion
paramodulate(Fresh, Hs, Premises, M) :-
  select(Into, Premises, [From]),
  premise(Into, Ts, Ks),
  first_fail(paramodulate_literal(Fresh, Hs, From), rewrite_count(Hs), Ks, Ms),
  instance(Into, Ts, Ms, M).

paramodulate_literal(_, Hs, _, K, M) :- matches(Hs, K, M).
paramodulate_literal(Fresh, Hs, From, K, '$lam'(Y, '$proof'(K), M)) :-
  premise(From, Ts, Ls),
  append(Before, [Eq|After], Ls),
  Eq = '$='(_, _, _),
  rewrite_literal(Fresh, Hs, K, Y, E, Eq, Body),
  append(Before, After, Others),
  first_fail(matches(Hs), matches_count(Hs), Others, Ms2),
  length(Before, N),
  length(Ms0, N),
  append(Ms0, Ms1, Ms2),
  append(Ms0, ['$lam'(E, '$proof'(Eq), Body)|Ms1], Ms),
  instance(From, Ts, Ms, M).

% the candidates for a literal that may be rewritten: its hypotheses, and the rewrite, which is not
% counted, so a literal that can only be rewritten comes first
rewrite_count(Hs, K, N) :- matches_count(Hs, K, N0), N is N0 + 1.

% equality factoring: as paramodulation, but the equation is a hypothesis for a literal A != B
equality_factor(Fresh, Hs, [Premise], M) :-
  premise(Premise, Ts, Ks),
  first_fail(factor_literal(Fresh, Hs), rewrite_count(Hs), Ks, Ms),
  instance(Premise, Ts, Ms, M).

factor_literal(_, Hs, K, M) :- matches(Hs, K, M).
factor_literal(Fresh, Hs, K, '$lam'(Y, '$proof'(K), H @ '$lam'(E, '$proof'(Eq), Body))) :-
  member(H-(~(~Eq)), Hs),
  Eq = '$='(_, _, _),
  rewrite_literal(Fresh, Hs, K, Y, E, Eq, Body).

% Body : ⊥ from Y : K and E : A = B: K rewritten one way or the other is refuted by a hypothesis
rewrite_literal(Fresh, Hs, K, Y, E, Eq, Body) :-
  orientation(Eq, E, Sort, L, R, Equation),
  member(X-(~K1), Hs),
  ( Target = K1 ; flip(K1, Target) ),
  rewritten(K, Target, rw(Sort, L, R), '$VAR'(Fresh), Motive),
  refutes(~K1, X, Target, M),
  curried('$rewrite', ['$abs'('$VAR'(Fresh):Sort, Motive), Equation, Y], Rw),
  applied(M, Rw, Body).
% ...or K becomes a trivial inequality, as when A = B is resolved with f(A) != f(B): K is S = S
% rewritten, for S either side of K, which superposition may first instantiate, by unifying a side of
% A = B with a subterm of K (g(f(X)) != X by f(g(a)) = a)
rewrite_literal(Fresh, _, ~K, Y, E, Eq, Y @ Rw) :-
  K = '$='(A, S0, T0),
  ( true ; superposed(Eq, K) ),
  ( S = S0 ; S = T0 ),
  orientation(Eq, E, Sort, L, R, Equation),
  rewritten('$='(A, S, S), K, rw(Sort, L, R), '$VAR'(Fresh), Motive),
  curried('$rewrite', ['$abs'('$VAR'(Fresh):Sort, Motive), Equation, '$refl'], Rw).

orientation('$='(S, A, B), E, S, A, B, E).
orientation('$='(S, A, B), E, S, B, A, '$sym' @ E).

% a side of the equation, not a variable, unifies with a compound subterm of K
superposed('$='(_, A, B), K) :-
  ( Side = A ; Side = B ),
  nonvar(Side),
  subterm(K, T),
  compound(T),
  unify_with_occurs_check(T, Side).

% literal K becomes K1 by rewriting L to R, of sort S, at some occurrences, which are Z in Motive;
% rewrites are only where the sort is S (a variable side would otherwise unify with any term), which
% the signature gives for each argument; type arguments are never rewritten
rewritten(~A, ~A1, Rw, Z, ~Motive) :- !, rewritten_atom(A, A1, Rw, Z, Motive).
rewritten(A, A1, Rw, Z, Motive) :- A1 \= ~_, rewritten_atom(A, A1, Rw, Z, Motive).

rewritten_atom(A, A1, Rw, Z, Motive) :-
  nonvar(A),
  A1 =.. [P|Us1],
  A =.. [P|Us],
  instance(A, Types, _, Ss, _),
  rewritten_arguments(Types, Ss, Rw, Z, Us, Us1, Vs),
  Motive =.. [P|Vs].

% the arguments: the type arguments Types are left as they are, and the others, of sorts Ss, rewritten
rewritten_arguments([], Ss, Rw, Z, Us, Us1, Vs) :- maplist(rewritten_term(Rw, Z), Ss, Us, Us1, Vs).
rewritten_arguments([_|Types], Ss, Rw, Z, [U|Us], [U1|Us1], [U|Vs]) :-
  unify_with_occurs_check(U, U1),
  rewritten_arguments(Types, Ss, Rw, Z, Us, Us1, Vs).

% U of sort S becomes U1, as V in the motive
rewritten_term(_, _, _, U, U1, U) :- U == U1, !.
rewritten_term(rw(Sort, L, R), Z, S, U, U1, Z) :-
  unify_with_occurs_check(S, Sort),
  unify_with_occurs_check(U, L),
  unify_with_occurs_check(U1, R).
rewritten_term(_, _, _, U, U1, U1) :- var(U), unify_with_occurs_check(U, U1).
rewritten_term(Rw, Z, _, U, U1, V) :-
  nonvar(U),
  compound(U1),
  U1 =.. [F|Us1],
  U =.. [F|Us],
  instance(U, Types, _, Ss, _),
  rewritten_arguments(Types, Ss, Rw, Z, Us, Us1, Vs),
  V =.. [F|Vs].

% definition unfolding: every occurrence of a defined symbol in the clause is replaced, innermost
% first, each by one rewrite with an instance of its definition; the instances are opened outermost,
% once each, so that every literal can use them
unfold(Fresh, Hs, [Clause|Definitions], M) :-
  sort(Definitions, Ds),
  maplist(definiendum, Ds, Defs),
  premise(Clause, Ts, Ks),
  foldl(unfold_literal(ctx('$VAR'(Fresh), Defs), Hs), Ks, Ms, [], Instances),
  instance(Clause, Ts, Ms, M0),
  foldl(open_instance, Instances, M0, M).

% a unit definition f(X_1, ..., X_n) = body, or body = f(X_1, ..., X_n), defines f/n
definiendum(D, def(D, F/N, Side)) :-
  premise(D, _, ['$='(_, A, B)]),
  ( Side = left, Def = A ; Side = right, Def = B ),
  pattern(Def),
  functor(Def, F, N).

% definition folding replaces each instance of the body of a function definition by the defined term:
% the conclusion is a variant of the premise once their defined function terms are unfolded, which the
% IR does by definition (ir:expanded/2), so the hypotheses of the conclusion refute the premise as they are
fold(_, Hs, [Clause|_], M) :-
  maplist(unfolded_hypothesis_terms, Hs, Us),
  premise(Clause, Ts, Ks0),
  maplist(terms_unfolded, Ks0, Ks),
  maplist(matches(Us), Ks, Ms),
  instance(Clause, Ts, Ms, M).

unfolded_hypothesis_terms(X-T0, X-T) :- terms_unfolded(T0, T).

% f(X_1, ..., X_n) with distinct variables
pattern(T) :-
  nonvar(T),
  T =.. [_|Xs],
  maplist(var, Xs),
  sort(Xs, Ys),
  same_length(Xs, Ys).

open_instance(instance(D, Us, Equation, E), M, N) :- instance(D, Us, ['$lam'(E, '$proof'(Equation), M)], N).

% literal K is unfolded by a chain of rewrites, from Y : K, and refuted by a hypothesis
unfold_literal(Ctx, Hs, K, M, Is0, Is) :-
  unfold_atom(K, Ctx, K1, []-Is0, Steps-Is),
  (   Steps == []
  ->  matches(Hs, K, M)
  ;   M = '$lam'(Y, '$proof'(K), Body),
      Ctx = ctx(Z, _),
      chain(Steps, Z, Y, W),
      member(X-(~K2), Hs),
      ( Target = K2 ; flip(K2, Target) ),
      unify_with_occurs_check(K1, Target),
      refutes(~K2, X, Target, Refutation),
      applied(Refutation, W, Body)
  ).

% the rewrites, most recent first, applied to Y
chain([], _, Y, Y).
chain([step(Sort, Motive, Equation)|Steps], Z, Y, R) :-
  chain(Steps, Z, Y, W),
  curried('$rewrite', ['$abs'(Z:Sort, Motive), Equation, W], R).

% the arguments of the atom are unfolded; frames(F, Done, Rest) record the context of the subterm
% being unfolded, from the inside out, with its unfolded left siblings Done (reversed) and the rest;
% type arguments are left as they are
unfold_atom(~A, Ctx, ~A1, S0, S) :- !, unfold_arguments(A, Ctx, [frame(~, [], [])], A1, S0, S).
unfold_atom(A, Ctx, A1, S0, S) :- unfold_arguments(A, Ctx, [], A1, S0, S).

unfold_arguments(T, Ctx, Frames, T1, S0, S) :-
  T =.. [F|As],
  type_arity(T, N),
  length(Types, N),
  append(Types, Us, As),
  reverse(Types, Done),
  unfold_list(Us, F, Done, Ctx, Frames, Vs, S0, S),
  append(Types, Vs, Bs),
  T1 =.. [F|Bs].

unfold_list([], _, _, _, _, [], S, S).
unfold_list([A|As], F, Done, Ctx, Frames, [B|Bs], S0, S) :-
  unfold_term(A, Ctx, [frame(F, Done, As)|Frames], B, S0, S1),
  unfold_list(As, F, [B|Done], Ctx, Frames, Bs, S1, S).

% innermost first: the arguments, then the term itself, whose body is unfolded again
unfold_term(T, _, _, T, S, S) :- var(T), !.
unfold_term(T, Ctx, Frames, T1, S0, S) :-
  unfold_arguments(T, Ctx, Frames, T0, S0, S1),
  Ctx = ctx(_, Defs),
  (   functor(T0, F, N), member(def(D, F/N, Side), Defs)
  ->  unfolded(D, Side, T0, Ctx, Frames, Body, S1, S2),
      unfold_term(Body, Ctx, Frames, T1, S2, S)
  ;   T1 = T0, S = S1
  ).

% T is replaced by Body, with an instance of definition D: a step with the motive of the frames,
% and the instance, unless the same one is already open
unfolded(D, Side, T, ctx(Z, _), Frames, Body, Steps-Is0, [step(Sort, Motive, Equation)|Steps]-Is) :-
  premise(D, Us, [Eq]),
  Eq = '$='(Sort, _, _),
  oriented(Side, Eq, E, T, Body, Equation),
  plug(Frames, Z, Motive),
  opening(D, Us, Eq, E, Is0, Is).

oriented(left, '$='(_, A, B), E, A, B, E).
oriented(right, '$='(_, A, B), E, B, A, '$sym' @ E).

% an instance of definition D is opened once
opening(D, Us, _, E, Is, Is) :- member(instance(D, Vs, _, E), Is), Vs == Us, !.
opening(D, Us, Equation, E, Is, [instance(D, Us, Equation, E)|Is]).

% the term with X in the context of the frames
plug([], T, T).
plug([frame(F, Done, Rest)|Frames], X, T) :-
  reverse(Done, Left),
  append(Left, [X|Rest], As),
  U =.. [F|As],
  plug(Frames, U, T).

% reverse unit propagation (see rup.pl) over ground premises: premises with variables are ignored,
% which is enough for Vampire's rat, over AVATAR's propositional clauses
rup(_, Hs, Premises, M) :-
  findall(P-Ls, (member(P, Premises), premise(P, [], Ls)), Clauses),
  rup(Hs, Clauses, M).

% AVATAR component clause: C | ~split, where split is defined as C
avatar_component(_, Hs, [_], H @ '$lam'(D, '$proof'(Split), M)) :-
  select(H-(~(~Split)), Hs, Others),
  split(Split, clause(Bs, Ls)),
  binder_variables(Bs, Ts),
  maplist(matches(Others), Ls, Ms),
  instance(D, Ts, Ms, M).
% ...or ~L | split, where split is defined as L: the definition is proved from two hypotheses,
% Y : ~T and X : T
avatar_component(Fresh, Hs, [_], H @ Intro) :-
  select(H-(~Split), Hs, Others),
  intro(Split, Fresh, _, Others, All, Y @ X, Intro),
  member(Y-(~T), All),
  member(X-U, All),
  U == T.

% Intro proves the definition of Split by M, with eigenvariables from Fresh0 and hypotheses for its literals
intro(Split, Fresh0, Fresh, Hs, Hs1, M, Intro) :-
  split(Split, Clause),
  clause_intro(Clause, Fresh0, Fresh, Hs, Hs1, M, Intro).

% Intro proves the clause by M, with eigenvariables from Fresh0 and hypotheses for its literals, then Hs
clause_intro(clause(Bs, Ls), Fresh0, Fresh, Hs, Hs1, M, Intro) :-
  binder_variables(Bs, Xs),
  number_vars(Xs, Fresh0, Fresh),
  hypotheses(Ls, Gs),
  append(Gs, Hs, Hs1),
  binders(Bs, Gs, Binders),
  lambdas(Binders, M, Intro).

% AVATAR split clause: split_1 | ... | split_n from the premise C_1 | ... | C_n
avatar_split(Fresh, Hs, [Premise|_], M) :-
  splits(Hs, Fresh, Hs, [], Premise, M).

splits([], _, Hs, Ds, Premise, M) :-
  premise(Premise, Ts, Ls),
  first_fail(split_literal(Hs, Ds), split_count(Hs, Ds), Ls, Ms),
  instance(Premise, Ts, Ms, M).
splits([H-(~(~Split))|Rest], Fresh, Hs, Ds, Premise, M) :-
  split(Split, Clause),
  splits(Rest, Fresh, Hs, [H-Split-Clause|Ds], Premise, M).
splits([H-(~Split)|Rest], Fresh0, Hs, Ds, Premise, H @ Intro) :-
  intro(Split, Fresh0, Fresh, Hs, Hs1, M, Intro),
  splits(Rest, Fresh, Hs1, Ds, Premise, M).

% a premise literal is refuted by a hypothesis, or by a ground unit definition, from H : ~~split
split_literal(Hs, _, L, M) :- matches(Hs, L, M).
split_literal(_, Ds, L, '$lam'(X, '$proof'(L), H @ '$lam'(D, '$proof'(Split), D @ M))) :-
  member(H-Split-clause([], [K]), Ds),
  matches([X-L], K, M).

split_count(Hs, Ds, L, N) :- findall(M, split_literal(Hs, Ds, L, M), Ms), length(Ms, N).
