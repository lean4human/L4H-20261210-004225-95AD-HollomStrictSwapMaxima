import Mathlib

open Finset
open scoped BigOperators

/-- A matching with one incident edge at each vertex. -/
def HollomSwapMaxima.Perfect {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬e.IsDiag) ∧ (∀ v : V, ∃! e : Sym2 V, e ∈ M ∧ v ∈ e)

def HollomSwapMaxima.edgeCount {V C : Type*} [DecidableEq C]
    (M : Finset (Sym2 V)) (c : Sym2 V → C) (q : C) : ℕ :=
  (M.filter fun e => c e = q).card

def HollomSwapMaxima.score {V C : Type*} [Fintype C] [DecidableEq C]
    (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) : ℤ :=
  ∑ q, |(HollomSwapMaxima.edgeCount M c q : ℤ) - (n : ℤ)|

def HollomSwapMaxima.swap {V : Type*} [DecidableEq V]
    (M : Finset (Sym2 V)) (u v x y : V) : Finset (Sym2 V) :=
  insert s(u, x) (insert s(v, y) ((M.erase s(u, v)).erase s(x, y)))

/-- Quantifying over both orientations of each edge tests both reconnections. -/
def HollomSwapMaxima.Strict {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) : Prop :=
  ∀ u v x y : V, s(u, v) ∈ M → s(x, y) ∈ M → s(u, v) ≠ s(x, y) →
    HollomSwapMaxima.score n M c < HollomSwapMaxima.score n (HollomSwapMaxima.swap M u v x y) c

def HollomSwapMaxima.host {V : Type*} [DecidableEq V] [Fintype (Sym2 V)] : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ¬e.IsDiag

def HollomSwapMaxima.Balanced {V C : Type*} [DecidableEq V] [Fintype V]
    [Fintype (Sym2 V)] [DecidableEq C] (n : ℕ) (c : Sym2 V → C) : Prop :=
  ∀ q, HollomSwapMaxima.edgeCount HollomSwapMaxima.host c q = n * (Fintype.card V - 1)

open HollomSwapMaxima (Perfect Strict Balanced score)

/-- Hollom's Question 4.1 with the two host assumptions and the gap in the same colouring. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 0 < k →
    ((∀ (V : Type) [DecidableEq V] [Fintype V] (n : ℕ), 0 < n →
        Fintype.card V = 2 * (k * n) →
        ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c →
          score n M c ≤ (if k ≤ 2 then 0 else 2) ∧
            ∃ N : Finset (Sym2 V), Perfect N ∧
              (∀ P : Finset (Sym2 V), Perfect P → score n N c ≤ score n P c) ∧
              0 ≤ score n M c - score n N c ∧ score n M c - score n N c ≤ 2) ∧
      ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
        ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
          Perfect M ∧ Strict n M c ∧ score n M c = (if k ≤ 2 then 0 else 2)) ∧
    ((∀ (V : Type) [DecidableEq V] [Fintype V] [Fintype (Sym2 V)] (n : ℕ), 0 < n →
        Fintype.card V = 2 * (k * n) →
        ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c → Balanced n c →
          score n M c ≤ (if k ≤ 3 then 0 else 2)) ∧
      ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
        ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
          Balanced n c ∧ Perfect M ∧ Strict n M c ∧ score n M c = (if k ≤ 3 then 0 else 2)) ∧
    (5 ≤ k →
      ∃ (c : Sym2 (Fin k × Bool) → Fin k) (M N : Finset (Sym2 (Fin k × Bool))),
        Balanced 1 c ∧ Perfect M ∧ Strict 1 M c ∧ score 1 M c = 2 ∧
          Perfect N ∧ score 1 N c = 0)
