import OwingsAction

namespace Owings

open Filter Function Set
open scoped Topology

/-- Extend a clopen color class on a closed subsystem to the whole ambient system. -/
theorem exists_clopen_extension {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] {S : Set X} (hS : IsClosed S) {H : Set S} (hH : IsClopen H) :
    ∃ C : Set X, IsClopen C ∧ ∀ x : S, (x : X) ∈ C ↔ x ∈ H := by
  have hClosed := hS.isClosedEmbedding_subtypeVal.isClosedMap
  have hAvoid : Subtype.val '' H ⊆ (Subtype.val '' Hᶜ : Set X)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hy ((Subtype.ext he) ▸ hx)
  obtain ⟨C, hC, hHC, hAvoidC⟩ := exists_clopen_of_closed_subset_open
    (hClosed H hH.isClosed) (hClosed Hᶜ hH.isOpen.isClosed_compl).isOpen_compl hAvoid
  refine ⟨C, hC, fun x => ⟨?_, fun hx => hHC ⟨x, hx, rfl⟩⟩⟩
  intro hx
  by_contra h
  exact hAvoidC hx ⟨x, h, rfl⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
theorem eventually_mem_clopen_iff {α : Type*} {l : Filter α} {f : α → X}
    {z : X} (hf : Tendsto f l (𝓝 z)) {C : Set X} (hC : IsClopen C) :
    ∀ᶠ k in l, f k ∈ C ↔ z ∈ C := by
  by_cases h : z ∈ C
  · have hEventually := hf.eventually (hC.isOpen.mem_nhds h)
    exact hEventually.mono fun _ hk => iff_of_true hk h
  · have hEventually := hf.eventually (hC.isClosed.isOpen_compl.mem_nhds h)
    exact hEventually.mono fun _ hk => iff_of_false hk h

theorem clopen_orbit_code (T : X → X) (hT : Continuous T) (x : X) (p : Ultrafilter ℕ)
    (C : Set X) (hC : IsClopen C) (n : ℕ) :
    ∀ᶠ k in (p : Filter ℕ), T^[k + n] x ∈ C ↔ T^[n] (orbitLimit T p x) ∈ C := by
  have ht := ((hT.iterate n).tendsto _).comp (orbitLimit_tendsto T p x)
  simpa only [comp_def, Nat.add_comm n, ← Function.iterate_add_apply] using
    (eventually_mem_clopen_iff ht hC)

theorem clopen_orbit_code_has_arbitrarily_late_blocks (T : X → X) (hT : Continuous T)
    (x : X) (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (C : Set X) (hC : IsClopen C) (hOrbit : ∀ i : ℕ, T^[i] (orbitLimit T p x) ∈ C)
    (R N : ℕ) : ∃ k ≥ N, ∀ i ≤ R, T^[k + i] x ∈ C := by
  have hTail : ∀ᶠ k in (p : Filter ℕ), N ≤ k := hp (eventually_ge_atTop N)
  have hBlock : ∀ᶠ k in (p : Filter ℕ), ∀ i ∈ Finset.range (R + 1), T^[k + i] x ∈ C :=
    (eventually_all_finset _).mpr fun i _ =>
      (clopen_orbit_code T hT x p C hC i).mono fun _ hk => hk.mpr (hOrbit i)
  obtain ⟨k, hk, hki⟩ := (hTail.and hBlock).exists
  exact ⟨k, hk, fun i hi => hki i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

end Owings
