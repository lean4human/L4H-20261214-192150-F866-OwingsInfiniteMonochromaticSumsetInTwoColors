import Mathlib

namespace Owings

open Set Function

/-- Clopen separation for an involution, as in Lemma 2.10 of Huang et al. -/
theorem exists_clopen_fundamental_domain {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ZeroDimensionalSpace X] (J : X → X) (hJ : Continuous J)
    (hJJ : Involutive J) (hFixed : ∀ x, J x ≠ x) (M : Set X) (hM : IsCompact M)
    (hSeparate : Disjoint M (J '' M)) :
    ∃ H : Set X, IsClopen H ∧ M ⊆ H ∧ ∀ x, x ∈ H ↔ J x ∉ H := by
  obtain ⟨W, hW, hMW, hWJ⟩ := exists_clopen_of_closed_subset_open
    hM.isClosed (hM.image hJ).isClosed.isOpen_compl hSeparate.subset_compl_right
  let U := W \ J ⁻¹' W
  have hU : IsClopen U := hW.diff (hW.preimage hJ)
  have hMU : M ⊆ U := by
    intro x hx
    exact ⟨hMW hx, fun hj => hWJ hj ⟨x, hx, rfl⟩⟩
  have hUJ : ∀ x ∈ U, J x ∉ U := fun _ hx hj => hx.2 hj.1
  have coverPoint : ∀ x : X, ∃ V : Set X,
      IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, J y ∉ V := by
    intro x
    obtain ⟨C, hC, hx, hSub⟩ :=
      exists_isClopen_mem_of_isOpen (U := ({J x} : Set X)ᶜ) isClosed_singleton.isOpen_compl
        (mem_compl_singleton_iff.mpr (hFixed x).symm)
    exact ⟨C \ J ⁻¹' C, hC.diff (hC.preimage hJ),
      ⟨hx, fun hj => hSub hj rfl⟩, fun _ hy hj => hy.2 hj.1⟩
  choose V hV using coverPoint
  obtain ⟨indices, hCover⟩ := isCompact_univ.elim_finite_subcover V
    (fun x => (hV x).1.isOpen) (fun x _ => mem_iUnion.mpr ⟨x, (hV x).2.1⟩)
  have finiteCover (s : Finset X) : ∃ H : Set X,
      IsClopen H ∧ U ⊆ H ∧ (∀ x ∈ H, J x ∉ H) ∧
        ∀ i ∈ s, V i ⊆ H ∪ J ⁻¹' H := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨U, hU, Subset.rfl, hUJ, by simp⟩
    | insert i s _ ih =>
      obtain ⟨H, hH, hUH, hHJ, hSH⟩ := ih
      let H' := H ∪ (V i \ (H ∪ J ⁻¹' H))
      have hHH' : H ⊆ H' := subset_union_left
      have hNew : ∀ x ∈ H', J x ∉ H' := by
        intro x hx hj
        rcases hx with hx | hx
        · rcases hj with hj | hj
          · exact hHJ x hx hj
          · exact hj.2 (Or.inr (by change J (J x) ∈ H; rw [hJJ x]; exact hx))
        · rcases hj with hj | hj
          · exact hx.2 (Or.inr hj)
          · exact (hV i).2.2 x hx.1 hj.1
      refine ⟨H', hH.union ((hV i).1.diff (hH.union (hH.preimage hJ))),
        hUH.trans hHH', hNew, ?_⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · by_cases h : x ∈ H ∪ J ⁻¹' H
        · exact (union_subset_union hHH' (preimage_mono hHH')) h
        · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact (union_subset_union hHH' (preimage_mono hHH')) (hSH j hj hx)
  obtain ⟨H, hH, hUH, hHJ, hVH⟩ := finiteCover indices
  refine ⟨H, hH, hMU.trans hUH, fun x => ⟨hHJ x, ?_⟩⟩
  intro hx
  have hAll := mem_iUnion.mp (hCover (mem_univ x))
  obtain ⟨i, hi⟩ := hAll
  obtain ⟨hi', hx'⟩ := mem_iUnion.mp hi
  exact (hVH i hi' hx').resolve_right hx

end Owings
