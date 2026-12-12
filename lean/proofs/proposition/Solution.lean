-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.Question

namespace D5.S3.Combinatorics.PerfectMatchings.HollomSwap

private theorem hollomSwapMaxima_perfect_iff {V : Type*} [DecidableEq V]
    (M : Finset (Sym2 V)) :
    Perfect M ↔ HollomSwapMaxima.Perfect M := by
  rfl

private theorem hollomSwapMaxima_score_eq {V C : Type*} [DecidableEq V] [Fintype C]
    [DecidableEq C] (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) :
    score n M c = HollomSwapMaxima.score n M c := by
  rfl

private theorem hollomSwapMaxima_strict_iff {V C : Type*} [DecidableEq V] [Fintype C]
    [DecidableEq C] (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) :
    Strict n M c ↔ HollomSwapMaxima.Strict n M c := by
  have swap_eq (u v x y : V) :
      swap M u v x y = HollomSwapMaxima.swap M u v x y := by
    first
    | rfl
    | ext e
      simp only [swap, HollomSwapMaxima.swap, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter, not_or] <;> tauto
  unfold Strict HollomSwapMaxima.Strict
  simp only [swap_eq, hollomSwapMaxima_score_eq]

private theorem hollomSwapMaxima_balanced_iff {V C : Type*} [DecidableEq V] [Fintype V]
    [Fintype (Sym2 V)] [DecidableEq C] (n : ℕ) (c : Sym2 V → C) :
    Balanced n c ↔ HollomSwapMaxima.Balanced n c := by
  unfold Balanced HollomSwapMaxima.Balanced host HollomSwapMaxima.host
    edges HollomSwapMaxima.edgeCount
  simp only [Nat.mul_comm]

theorem _root_.wishpool_solution : wishpool_target_prop := by
  intro k hk
  simpa only [hollomSwapMaxima_perfect_iff, hollomSwapMaxima_score_eq,
    hollomSwapMaxima_strict_iff, hollomSwapMaxima_balanced_iff] using (result k hk)

end D5.S3.Combinatorics.PerfectMatchings.HollomSwap
