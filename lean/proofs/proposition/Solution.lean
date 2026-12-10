-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.Question

open D5.S3.Combinatorics.PerfectMatchings.HollomSwap

private theorem hollomSwapMaxima_strict_iff {V C : Type*} [DecidableEq V] [Fintype C]
    [DecidableEq C] (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) :
    Strict n M c ↔ HollomSwapMaxima.Strict n M c := by
  have transport {A B : Finset (Sym2 V)} (hlt : score n M c < score n A c) (he : A = B) :
      score n M c < score n B c := he ▸ hlt
  constructor
  all_goals
    intro h u v x y hu hx hne
    refine transport (h u v x y hu hx hne) ?_
    first
    | rfl
    | ext e
      simp only [swap, HollomSwapMaxima.swap, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter, not_or] <;> tauto

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  simpa only [hollomSwapMaxima_strict_iff, Perfect, HollomSwapMaxima.Perfect,
    Balanced, HollomSwapMaxima.Balanced, host, HollomSwapMaxima.host, score,
    HollomSwapMaxima.score, dev, edges, HollomSwapMaxima.edgeCount, Nat.mul_comm] using
    (D5.S3.Combinatorics.PerfectMatchings.HollomSwap.result k hk)
