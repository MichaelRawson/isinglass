/*
Normal forms of formulas: keys to compare the parent and the conclusion of a preprocessing step
(transform.pl), approximately, so that small differences in how a prover implements it do not matter.

  normal(Mode, F, K)

K is a ground key for the formula F, which is canonical (logic.pl). Formulas with the same key are
equivalent. Mode is the transformation that the step performs, and decides what the key forgets:

  base         names of bound variables, ~~, F => G as ~F | G, nesting of & and |, the units $true
               of & and $false of |, the order of operands, the orientation of equations, and vacuous
               binders
  ennf         as base, and negation is pushed to the atoms, but for that of <=>
  nnf          as ennf, and <=> is expanded
  simplify     as base, and $true and $false are simplified away, and F => F and F <=> F are $true (but
               not F | ~F, which provers keep)
  pure(Ss)     as simplify, with the atoms of a predicate N/A replaced by V, for each N/A-V in Ss
  skolem(Ss)   as ennf, and Skolemisation is forgotten: bound variables and the terms of the
               Skolem symbols Ss (an assoc) are all '$skolem' (a ? of the parent is a ! of its
               complement, so the variables of both are)

The key of F & G is and(Ks), and of F | G or(Ks), where Ks are the keys of the operands, flattened,
sorted and without duplicates.
*/
:- module(normal, [normal/3, simplifies/1, nnf/2, contradiction/1]).
:- use_module(library(lists)).
:- use_module(library(assoc)).
:- use_module(ops).
:- use_module(logic).

% the formula is first reshaped, then its bound variables are named again (as binders may have gone),
% and then its operands are ordered
normal(Mode, F, K) :-
  shape(Mode, F, F1),
  canonical(F1, F2),
  key(F2, K).

% the negation normal form of a canonical formula, canonical
nnf(F, G) :-
  opened(F, F1),
  shape(nnf, F1, F2),
  canonical(F2, G).

pushes(ennf).
pushes(nnf).
pushes(skolem(_)).

simplifies(simplify).
simplifies(pure(_)).

shape(_, '$true', '$true') :- !.
shape(_, '$false', '$false') :- !.
shape(Mode, ~F, K) :- !, negated(Mode, F, K).
shape(Mode, (F & G), K) :- !,
  shape(Mode, F, A), shape(Mode, G, B), conjunction(Mode, A, B, K).
shape(Mode, (F | G), K) :- !,
  shape(Mode, F, A), shape(Mode, G, B), disjunction(Mode, A, B, K).
shape(Mode, (F => G), K) :- simplifies(Mode), !,
  shape(Mode, F, A), shape(Mode, G, B),
  ( A == B -> K = '$true' ; negation(Mode, A, C), disjunction(Mode, C, B, K) ).
shape(Mode, (F => G), K) :- !, shape(Mode, (~F | G), K).
shape(nnf, (F <=> G), K) :- !, shape(nnf, ((~F | G) & (F | ~G)), K).
shape(Mode, (F <=> G), K) :- !,
  shape(Mode, F, A), shape(Mode, G, B), equivalence(Mode, A, B, K).
shape(skolem(Ss), F, K) :- quantifier(F, _, B, G), !,
  blurred_binder(B, G, G1), shape(skolem(Ss), G1, K).
shape(Mode, F, K) :-
  quantifier(F, Q, X:S, G), !,
  shape(Mode, G, K0),
  ( occurs(X, K0) -> K =.. [Q, X:S, K0] ; K = K0 ).
shape(pure(Ss), A, V) :- functor(A, N, Arity), memberchk(N/Arity-V, Ss), !.
shape(skolem(Ss), A, K) :- !, blurred(Ss, A, K).
shape(_, A, A).

% the shape of ~F
negated(Mode, ~F, K) :- !, shape(Mode, F, K).
negated(nnf, (F <=> G), K) :- !, shape(nnf, ((F | G) & (~F | ~G)), K).
negated(Mode, F, K) :- pushes(Mode), pushed(F, G), !, shape(Mode, G, K).
negated(Mode, F, K) :- shape(Mode, F, A), negation(Mode, A, K).

pushed('$true', '$false').
pushed('$false', '$true').
pushed((F & G), (~F | ~G)).
pushed((F | G), (~F & ~G)).
pushed((F => G), (F & ~G)).
pushed('!'(B, F), '?'(B, ~F)).
pushed('?'(B, F), '!'(B, ~F)).

negation(_, ~A, A) :- !.
negation(Mode, '$true', '$false') :- simplifies(Mode), !.
negation(Mode, '$false', '$true') :- simplifies(Mode), !.
negation(_, A, ~A).

conjunction(_, '$true', B, B) :- !.
conjunction(_, A, '$true', A) :- !.
conjunction(Mode, A, B, '$false') :- simplifies(Mode), ( A == '$false' ; B == '$false' ), !.
conjunction(_, A, B, (A & B)).

disjunction(_, '$false', B, B) :- !.
disjunction(_, A, '$false', A) :- !.
disjunction(Mode, A, B, '$true') :- simplifies(Mode), ( A == '$true' ; B == '$true' ), !.
disjunction(_, A, B, (A | B)).

equivalence(Mode, '$true', B, B) :- simplifies(Mode), !.
equivalence(Mode, A, '$true', A) :- simplifies(Mode), !.
equivalence(Mode, '$false', B, K) :- simplifies(Mode), !, negation(Mode, B, K).
equivalence(Mode, A, '$false', K) :- simplifies(Mode), !, negation(Mode, A, K).
equivalence(Mode, A, B, '$true') :- simplifies(Mode), A == B, !.
equivalence(_, A, B, (A <=> B)).

% the binder X, bound in G, replaced by '$skolem': one named canonically is blurred in the atoms
% (blurred/3), which saves a pass over G for each binder
blurred_binder(X:_, G, G) :- nonvar(X), X = '$BOUND'(_), !.
blurred_binder(X:_, G0, G) :- substitute(X, '$skolem', G0, G).

% the terms of the Skolem symbols Ss in T replaced by '$skolem'
blurred(_, T, T) :- var(T), !.
blurred(_, '$BOUND'(_), '$skolem') :- !.
blurred(Ss, T, '$skolem') :- functor(T, F, _), get_assoc(F, Ss, _), !.
blurred(_, T, T) :- \+ compound(T), !.
blurred(Ss, T0, T) :- map_arguments(blurred(Ss), T0, T).


% the key of a canonical formula
key((F & G), K) :- !, junction(and, '&', (F & G), K).
key((F | G), K) :- !, junction(or, '|', (F | G), K).
key((F <=> G), iff(Ks)) :- !, key(F, A), key(G, B), ( B @< A -> Ks = [B, A] ; Ks = [A, B] ).
% (~(~A | ~A) is A, once its operands are without duplicates)
key(~F, K) :- !, key(F, K0), ( K0 = ~K1 -> K = K1 ; K = ~K0 ).
key(F, K) :- quantifier(F, Q, B, G), !, key(G, K0), K =.. [Q, B, K0].
key('$='(S, A, B), K) :- !, ( B @< A -> K = '$='(S, B, A) ; K = '$='(S, A, B) ).
key(A, A).

% the operands of nested Op, their keys spliced into one sorted list, which is the key if alone
junction(Name, Op, F, K) :-
  operands(Op, F, Fs, []),
  maplist(key, Fs, Ks0),
  foldl(spliced(Name), Ks0, Ks1, []),
  sort(Ks1, Ks),
  ( Ks = [K] -> true ; K =.. [Name, Ks] ).

operands(Op, F, Fs0, Fs) :- compound(F), F =.. [Op, G, H], !, operands(Op, G, Fs0, Fs1), operands(Op, H, Fs1, Fs).
operands(_, F, [F|Fs], Fs).

spliced(Name, K, Ks0, Ks) :- ( K =.. [Name, Ls] -> append(Ls, Ks, Ks0) ; Ks0 = [K|Ks] ).

% F is false by its key simplified further, as E simplifies ~(p <=> p) and ~(p => p) to ~$true. Not a
% key of its own: tautologies that a prover keeps, p | ~p say, would all be $true in the pool
contradiction(F) :- normal(simplify, F, K), simplified(K, '$false').

% the key K0 with $true and $false simplified away, and with them complementary operands of & and |,
% and F <=> F
simplified(and(Ks), K) :- !, maplist(simplified, Ks, Ks1), simplified_junction(and, '$false', '$true', Ks1, K).
simplified(or(Ks), K) :- !, maplist(simplified, Ks, Ks1), simplified_junction(or, '$true', '$false', Ks1, K).
simplified(iff([A0, B0]), K) :- !, simplified(A0, A), simplified(B0, B), simplified_iff(A, B, K).
simplified(~K0, K) :- !, simplified(K0, K1), complemented_key(K1, K).
simplified(K0, K) :-
  K0 =.. [Q, B, G0], ( Q == '!' ; Q == '?' ), !,
  simplified(G0, G),
  ( ( G == '$true' ; G == '$false' ) -> K = G ; K =.. [Q, B, G] ).
simplified(K, K).

% the operands Ks of a junction Name, spliced and sorted again: an absorbing operand, or one with its
% complement, is the key, and units are dropped
simplified_junction(Name, Absorbing, Unit, Ks0, K) :-
  foldl(spliced(Name), Ks0, Ks1, []),
  sort(Ks1, Ks2),
  (   ( memberchk(Absorbing, Ks2) ; member(~L, Ks2), memberchk(L, Ks2) )
  ->  K = Absorbing
  ;   exclude(==(Unit), Ks2, Ks),
      ( Ks = [] -> K = Unit ; Ks = [K] -> true ; K =.. [Name, Ks] )
  ).

simplified_iff(A, B, '$true') :- A == B, !.
simplified_iff(A, B, K) :- A == '$true', !, K = B.
simplified_iff(A, B, K) :- B == '$true', !, K = A.
simplified_iff(A, B, K) :- A == '$false', !, complemented_key(B, K).
simplified_iff(A, B, K) :- B == '$false', !, complemented_key(A, K).
simplified_iff(A, B, K) :- complemented_key(A, C), C == B, !, K = '$false'.
simplified_iff(A, B, iff(Ks)) :- msort([A, B], Ks).

complemented_key('$true', '$false') :- !.
complemented_key('$false', '$true') :- !.
complemented_key(~K, K) :- !.
complemented_key(K, ~K).
