import Mathlib

open Filter

namespace Owings

/-- Filter form of Lemma 3.4 of Huang, Lian, Shao, Xiao, Xu and Zhang. -/
theorem increasing_sumset_of_eventually
    (p : Filter ℕ) [NeBot p] (hp : p ≤ atTop) (A : Set ℕ)
    (hshift : ∀ᶠ x in p, ∀ᶠ y in p, x+y ∈ A)
    (hdouble : ∀ᶠ x in p, x+x ∈ A) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ (∀ n, 0 < v n) ∧
      ∀ i j, v i + v j ∈ A := by
  classical
  let Good := {x : ℕ // (∀ᶠ y in p, x+y ∈ A) ∧ x+x ∈ A ∧ 0 < x}
  have step (n : ℕ) (v : ∀ i, i < n → Good) :
      ∃ x : Good, ∀ i (hi : i < n), (v i hi).1 < x.1 ∧ (v i hi).1 + x.1 ∈ A := by
    have hall : ∀ᶠ x in p, ∀ i (hi : i < n), (v i hi).1 < x ∧ (v i hi).1+x ∈ A := by
      have hf : ∀ᶠ x in p, ∀ i : Fin n, (v i i.isLt).1 < x ∧ (v i i.isLt).1+x ∈ A := by
        rw [eventually_all]
        intro i
        have ht : ∀ᶠ x in p, (v i i.isLt).1 < x := hp (eventually_gt_atTop _)
        exact ht.and (v i i.isLt).2.1
      exact hf.mono (fun x h i hi => h ⟨i, hi⟩)
    obtain ⟨x, ⟨hx, hd, hpos⟩, hprev⟩ :=
      ((hshift.and (hdouble.and (hp (eventually_gt_atTop 0)))).and hall).exists
    exact ⟨⟨x, hx, hd, hpos⟩, hprev⟩
  let next (n : ℕ) (v : ∀ i, i < n → Good) : Good := Classical.choose (step n v)
  have next_spec (n : ℕ) (v : ∀ i, i < n → Good) :
      ∀ i (hi : i < n), (v i hi).1 < (next n v).1 ∧ (v i hi).1 + (next n v).1 ∈ A :=
    Classical.choose_spec (step n v)
  let seq : ℕ → Good := fun n => Nat.strongRecOn n next
  have eq_next (n : ℕ) : seq n = next n (fun i _ => seq i) := by
    exact Nat.strongRecOn_eq next n
  have hprev (i j : ℕ) (hij : i < j) :
      (seq i).1 < (seq j).1 ∧ (seq i).1 + (seq j).1 ∈ A := by
    rw [eq_next j]
    exact next_spec j (fun i _ => seq i) i hij
  refine ⟨fun i => (seq i).1, fun i j hij => (hprev i j hij).1,
    fun i => (seq i).2.2.2, fun i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hprev i j hij).2
  · exact (seq i).2.2.1
  · simpa only [add_comm] using (hprev j i hji).2

end Owings
