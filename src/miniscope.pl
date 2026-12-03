/*
Miniscoping: quantifiers moved inwards, as far as they go, in a canonical formula whose negations are
on atoms only. A ! is distributed over &, and moved past the operands of | that it does not bind; a ?
is the dual. Formulas that differ by such moves have the same miniscoped form, but for the order of
operands.

  miniscoped(F, G)                  G is the miniscoped form of F
  miniscope(Fresh, X-F, Y-G, M, M1) M is M1 : ⊥ with the hypothesis X : F replaced by Y : G

Each move is a lemma, proved by refuting its negation; Fresh is the next eigenvariable.
*/
:- module(miniscope, [miniscope/5, lemma/6]).
:- use_module(library(lists)).
:- use_module(ops).
:- op(200, yfx, @). % as exported by ops, which Trealla ignores
:- use_module(logic).
:- use_module(ir).
:- use_module(utils).

miniscoped(F0, G) :- inwards(F0, G0), canonical(G0, G).

inwards((F0 & G0), (F & G)) :- !, inwards(F0, F), inwards(G0, G).
inwards((F0 | G0), (F | G)) :- !, inwards(F0, F), inwards(G0, G).
inwards(F0, G) :- quantifier(F0, Q, B, T0), !, inwards(T0, T), moved(Q, B, T, G).
inwards(F, F).

% G is the quantifier Q over the binder B of T, which is miniscoped, moved inwards
moved(_, X:_, T, T) :- \+ occurs(X, T), !.
moved(Q, B, T, G) :- distributes(Q, Op), T =.. [Op, T1, T2], !, moved(Q, B, T1, G1), moved(Q, B, T2, G2), G =.. [Op, G1, G2].
moved(Q, B, T, G) :- separated(Q, B, T, Op, T1, T2), !, moved(Q, B, T2, G2), G =.. [Op, T1, G2].
moved(Q, B, T, G) :- quantify(Q, [B], T, G).

distributes('!', '&').
distributes('?', '|').

past('!', '|').
past('?', '&').

% T is equivalent to T1 Op T2, with T1 those of its operands that do not have the variable X, of which
% there are some, and T2 the others
separated(Q, X:_, T, Op, T1, T2) :-
  past(Q, Op),
  operands(Op, T, Ts, []),
  included_excluded(occurs(X), Ts, Bound, Free),
  Free = [_|_], Bound = [_|_],
  joined(Free, Op, T1),
  joined(Bound, Op, T2).

operands(Op, T, Ts0, Ts) :- T =.. [Op, T1, T2], !, operands(Op, T1, Ts0, Ts1), operands(Op, T2, Ts1, Ts).
operands(_, T, [T|Ts], Ts).

joined([T], _, T) :- !.
joined([T|Ts], Op, F) :- joined(Ts, Op, G), F =.. [Op, T, G].

/********************************************************************************
 * proofs
 ********************************************************************************/

miniscope(Fresh, X-F, Y-G, M, M1) :-
  miniscoped(F, G),
  lemma(G, N, R, Y, M1, M),
  refuted(Fresh, X-F, N-G, R).

% M is M1 : ⊥ with Y : G bound to its proof, which is that R : ⊥ with N : ~G
lemma(G, N, R, Y, M1, '$lam'(Y, '$proof'(G), M1) @ ('$dne' @ '$lam'(N, '$proof'(~G), R))).

% M refutes X : F and N : ~G, for G the miniscoped form of F
refuted(_, X-F, N-G, N @ X) :- F == G, !.
refuted(Fresh, X-(F1 & F2), N-(G1 & G2), '$and' @ X @ '$lam'(X1, '$inferred', '$lam'(X2, '$inferred', M))) :- !,
  M = '$nand' @ N @ '$lam'(N1, '$inferred', M1) @ '$lam'(N2, '$inferred', M2),
  refuted(Fresh, X1-F1, N1-G1, M1),
  refuted(Fresh, X2-F2, N2-G2, M2).
refuted(Fresh, X-(F1 | F2), N-(G1 | G2), '$nor' @ N @ '$lam'(N1, '$inferred', '$lam'(N2, '$inferred', M))) :- !,
  M = '$or' @ X @ '$lam'(X1, '$inferred', M1) @ '$lam'(X2, '$inferred', M2),
  refuted(Fresh, X1-F1, N1-G1, M1),
  refuted(Fresh, X2-F2, N2-G2, M2).
refuted(Fresh, X-F, N-G, M) :-
  quantifier(F, Q, B, T),
  miniscoped(T, U),
  weaker(Fresh, Q, B, X-T, Y-U, Fresh1-A-K-R, M, M1),
  refuted(Fresh1, A, K, R),
  moving(Fresh, Q, B, Y-U, N-G, M1).

% M is M1 : ⊥ with a lemma Y : Q B U from X : Q B T, where R refutes A and K, which are the instances
% of T and (negated) U for an eigenvariable
weaker(Fresh, Q, B, X-T, Y-U, Fresh1-(A-TE)-(K-UE)-R, M, M1) :-
  Fresh1 is Fresh + 1,
  quantified(Q, B, U, G),
  lemma(G, N, Refutation, Y, M1, M),
  instance(Fresh, B, T, E, TE),
  instance(Fresh, B, U, E, UE),
  B = _:S,
  opened_both(Q, B, X, N, A-TE, K-UE, E:S, R, Refutation).

opened_both('!', _, X, N, A-T, K-_, E:S, R, '$nall' @ N @ '$lam'(E, S, '$lam'(K, '$inferred', '$lam'(A, '$proof'(T), R) @ (X @ E)))).
opened_both('?', B, X, N, A-_, K-U, E:S, R, '$ex' @ X @ '$lam'(E, S, '$lam'(A, '$inferred', M))) :- no_instance(B, N, E, K-U, R, M).

% M is R : ⊥ with K : ~U, the instance for E of N : ~ ? B ...
no_instance(B, N, E, K-U, R, Rule @ N @ '$lam'(Z, '$inferred', '$lam'(K, '$proof'(~U), R) @ (Z @ E))) :- not_exists_rule(B, Rule).

% the formula Q B T, whose variable is named canonically
quantified(Q, X:S, T0, F) :-
  substitute(X, V, T0, T),
  quantify(Q, [V:S], T, F0),
  canonical(F0, F).

instance(Fresh, X:_, T, '$VAR'(Fresh), TE) :- substitute(X, '$VAR'(Fresh), T, TE).

% M refutes Y : Q B T and N : ~G, for T miniscoped and G its moved form (as moved/4)
moving(Fresh, Q, B, Y-T, N-_, M) :- B = X:_, \+ occurs(X, T), !, vacuous(Q, Fresh, B, Y, N, M).
moving(Fresh, Q, B, Y-T, N-G, M) :- distributes(Q, Op), T =.. [Op, T1, T2], !,
  G =.. [Op, G1, G2],
  distributed(Q, Fresh, B, Y, T1, T2, N, G1, G2, M).
moving(Fresh, Q, B, Y-T, N-G, M) :- separated(Q, B, T, Op, T1, T2), !,
  G =.. [Op, _, G2],
  U =.. [Op, T1, T2],
  weaker(Fresh, Q, B, Y-T, Z-U, _-(A-TE)-(K-UE)-R, M, M1),
  regrouped(Op, A-TE, K-UE, R),
  past(Q, Fresh, B, Z, T1, T2, N, G2, M1).
moving(_, _, _, Y-_, N-_, N @ Y).

% a ! of a vacuous variable has an instance, for any term (closed later)
vacuous('!', _, _, Y, N, N @ (Y @ _)).
vacuous('?', Fresh, _:S, Y, N, '$ex' @ Y @ '$lam'('$VAR'(Fresh), S, '$lam'(A, '$inferred', N @ A))).

% the operands T1 and T2 of T each under the quantifier
distributed('!', Fresh, B, Y, T1, T2, N, G1, G2, '$nand' @ N @ '$lam'(N1, '$inferred', M1) @ '$lam'(N2, '$inferred', M2)) :-
  conjunct(Fresh, B, '!', Y, T1, T2, T1, N1-G1, M1),
  conjunct(Fresh, B, '!', Y, T1, T2, T2, N2-G2, M2).
distributed('?', Fresh, B, Y, T1, T2, N, G1, G2, '$nor' @ N @ '$lam'(N1, '$inferred', '$lam'(N2, '$inferred', M))) :-
  B = _:S,
  M = '$ex' @ Y @ '$lam'(E, S, '$lam'(A, '$inferred', '$or' @ A @ '$lam'(A1, '$inferred', M1) @ '$lam'(A2, '$inferred', M2))),
  E = '$VAR'(Fresh),
  Fresh1 is Fresh + 1,
  disjunct(Fresh1, B, E, A1-T1, N1-G1, M1),
  disjunct(Fresh1, B, E, A2-T2, N2-G2, M2).

% M refutes Y : Q B (T1 & T2) and N : ~G, where G is T, the one or the other, moved
conjunct(Fresh, B, Q, Y, T1, T2, T, N-G, M) :-
  weaker(Fresh, Q, B, Y-(T1 & T2), Z-T, _-(A-_)-(K-_)-R, M, M1),
  R = '$and' @ A @ '$lam'(A1, '$inferred', '$lam'(A2, '$inferred', K @ A0)),
  ( T == T1 -> A0 = A1 ; A0 = A2 ),
  moving(Fresh, Q, B, Z-T, N-G, M1).

% M refutes A : T for the instance E, and N : ~G, for G the moved form of ? B T
disjunct(Fresh, B, E, A-T, N-G, M) :-
  quantified('?', B, T, F),
  lemma(F, K, R, Z, M1, M),
  B = X:_,
  substitute(X, E, T, TE),
  no_instance(B, K, E, L-TE, L @ A, R),
  moving(Fresh, '?', B, Z-T, N-G, M1).

% the quantifier of Y : Q B (T1 Op T2) moved past T1, in which its variable does not occur
past('!', Fresh, B, Y, T1, T2, N, G2, '$nor' @ N @ '$lam'(N1, '$inferred', '$lam'(N2, '$inferred', M))) :-
  weaker(Fresh, '!', B, Y-(T1 | T2), Z-T2, _-(A-_)-(K-_)-R, M, M1),
  R = '$or' @ A @ '$lam'(A1, '$inferred', N1 @ A1) @ '$lam'(A2, '$inferred', K @ A2),
  moving(Fresh, '!', B, Z-T2, N2-G2, M1).
past('?', Fresh, B, Y, T1, T2, N, G2, '$nand' @ N @ '$lam'(N1, '$inferred', M1) @ '$lam'(N2, '$inferred', M2)) :-
  B = _:S,
  M1 = '$ex' @ Y @ '$lam'('$VAR'(Fresh), S, '$lam'(A, '$inferred', '$and' @ A @ '$lam'(A1, '$inferred', '$lam'(_, '$inferred', N1 @ A1)))),
  conjunct(Fresh, B, '?', Y, T1, T2, T2, N2-G2, M2).

% R refutes A : T and K : ~U, where U has the operands of T in another order
regrouped('|', A-T, K-U, R) :- negated_operands(K-U, Ns, [], R, R1), each_operand('|', A-T, Ns, R1).
regrouped('&', A-T, K-U, R) :- conjuncts(A-T, As, [], R, R1), each_operand('&', K-U, As, R1).

negated_operands(N-(F | G), Ns0, Ns, '$nor' @ N @ '$lam'(N1, '$inferred', '$lam'(N2, '$inferred', M)), M2) :- !,
  negated_operands(N1-F, Ns0, Ns1, M, M1),
  negated_operands(N2-G, Ns1, Ns, M1, M2).
negated_operands(H, [H|Ns], Ns, M, M).

conjuncts(A-(F & G), As0, As, '$and' @ A @ '$lam'(A1, '$inferred', '$lam'(A2, '$inferred', M)), M2) :- !,
  conjuncts(A1-F, As0, As1, M, M1),
  conjuncts(A2-G, As1, As, M1, M2).
conjuncts(H, [H|As], As, M, M).

% each branch of a disjunction, or of a negated conjunction, is refuted by the one of Hs of its formula
each_operand(Op, X-F, Hs, Rule @ X @ '$lam'(X1, '$inferred', M1) @ '$lam'(X2, '$inferred', M2)) :- F =.. [Op, F1, F2], !,
  branching(Op, Rule),
  each_operand(Op, X1-F1, Hs, M1),
  each_operand(Op, X2-F2, Hs, M2).
each_operand(Op, X-F, Hs, M) :- member(Y-G, Hs), F == G, !, contradiction(Op, X, Y, M).

branching('|', '$or').
branching('&', '$nand').

% X : F of a disjunction with Y : ~F, or X : ~F of a negated conjunction with Y : F
contradiction('|', X, Y, Y @ X).
contradiction('&', X, Y, X @ Y).
