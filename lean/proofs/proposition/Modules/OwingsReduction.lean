import OwingsDynamics
import OwingsClopen

namespace Owings

open Filter Function Set
open scoped Topology Pointwise
local instance : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup

theorem exists_recolored_counterexample
    (b : ℕ → Bool)
    (bad : ¬ ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, b (w i + w j) = color) :
    ∃ h : ℕ → Bool,
      (∀ R N : ℕ, ∃ k ≥ N, ∀ i ≤ R, h (k+i) = true) ∧
      (∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
        resolvedColor (p+p) h = !(resolvedColor (p.map (fun n => 2*n)) h)) := by
  classical
  let c : ℤ → Bool := fun t => b (2*t.toNat)
  let x := sampling c
  let Ω := omegaLimit (atTop : Filter ℕ) (fun n => step^[n]) {x}
  have hΩ : IsClosed Ω := isClosed_omegaLimit _ _ _
  have hΩNonempty : Ω.Nonempty := nonempty_omegaLimit _ _ _ (singleton_nonempty x)
  have hFree : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop → orbitLimit step p x ∈ Ω :=
    fun p hp => (mem_omegaLimit_iff_free_orbitLimit step x _).mpr ⟨p, hp, rfl⟩
  have hDoubleMap : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2*n; omega) tendsto_id
  have hΩstep : MapsTo step Ω Ω := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (mem_omegaLimit_iff_free_orbitLimit step x y).mp hy
    have hShift := orbitLimit_map_add step step_continuous 1 id p x
    have h := hFree (p.map (fun n => 1 + n))
      (free_map p hp _ (tendsto_atTop_mono (fun n => Nat.le_add_left n 1) tendsto_id))
    change orbitLimit step (p.map (fun n => 1+n)) x ∈ Ω at h
    simp only [id_eq, Ultrafilter.map_id, Function.iterate_one] at hShift
    exact hShift ▸ h
  have hCommute : Function.Commute complement step := fun _ => rfl
  have hOpposite : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      orbitLimit step (p+p) x = complement (orbitLimit step (p.map (fun n => 2*n)) x) :=
    affine_opposite_orbitLimit b c (by intro _ _; rfl) bad
  have hΩJ : MapsTo complement Ω Ω := by
    intro y hy
    have he := omegaLimit_complement_image step complement step_continuous
      hCommute complement_involutive x hOpposite
    change complement '' Ω = Ω at he
    rw [← he]
    exact mem_image_of_mem complement hy
  obtain ⟨M, hMΩ, hMNonempty, hMClosed, hMInv, hMinimal⟩ :=
    exists_minimal_forward_subsystem step step_continuous Ω hΩ hΩNonempty hΩstep
  obtain ⟨y, hy⟩ := hMNonempty
  obtain ⟨q, hq, hqy⟩ := (mem_omegaLimit_iff_free_orbitLimit step x y).mp (hMΩ hy)
  have hqM : orbitLimit step q x ∈ M := hqy ▸ hy
  have hDisjoint := minimal_disjoint_complement step complement doubling step_continuous
    complement_continuous hCommute complement_involutive complement_no_fixed
    (fun z => doubling_complement z) x (by
      intro p hp
      rw [doubling_orbitLimit]
      exact hOpposite p hp) M hMClosed hMInv hMinimal q hq hqM
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ.isCompact
  let J : Ω → Ω := fun z => ⟨complement z, hΩJ z.property⟩
  have hJ : Continuous J := (complement_continuous.comp continuous_subtype_val).subtype_mk _
  have hJJ : Involutive J := fun z => Subtype.ext (complement_involutive z)
  have hJFixed : ∀ z, J z ≠ z := fun z hz => complement_no_fixed z (congrArg Subtype.val hz)
  let M' : Set Ω := Subtype.val ⁻¹' M
  have hM' : IsCompact M' := (hMClosed.preimage continuous_subtype_val).isCompact
  have hDisjoint' : Disjoint M' (J '' M') := by
    rw [Set.disjoint_left]
    rintro z hz ⟨v, hv, rfl⟩
    exact Set.disjoint_left.mp hDisjoint hz ⟨v, hv, rfl⟩
  obtain ⟨H, hH, hMH, hHFlip⟩ :=
    exists_clopen_fundamental_domain J hJ hJJ hJFixed M' hM' hDisjoint'
  obtain ⟨C, hC, hCH⟩ := exists_clopen_extension hΩ hH
  let h : ℕ → Bool := fun n => decide (step^[n] x ∈ C)
  refine ⟨h, ?_, ?_⟩
  · intro R N
    have hOrbit : ∀ n : ℕ, step^[n] (orbitLimit step q x) ∈ C := by
      intro n
      have hz : step^[n] (orbitLimit step q x) ∈ M := (hMInv.iterate n) hqM
      exact (hCH ⟨_, hMΩ hz⟩).mpr (hMH hz)
    obtain ⟨k, hk, hb⟩ := clopen_orbit_code_has_arbitrarily_late_blocks step step_continuous
      x q hq C hC hOrbit R N
    exact ⟨k, hk, fun i hi => by simp [h, hb i hi]⟩
  · intro p hp
    have hRead (r : Ultrafilter ℕ) : resolvedColor r h = decide (orbitLimit step r x ∈ C) := by
      have ht : ∀ᶠ n in (r : Filter ℕ), step^[n] x ∈ C ↔ orbitLimit step r x ∈ C :=
        eventually_mem_clopen_iff (orbitLimit_tendsto step r x) hC
      obtain ⟨n, hn, hn'⟩ := ((resolvedColor_eventual r h).and ht).exists
      simpa only [h, propext hn'] using hn.symm
    rw [hRead, hRead, hOpposite p hp]
    let z : Ω := ⟨orbitLimit step (p.map (fun n => 2*n)) x, hFree _ (free_map _ hp _ hDoubleMap)⟩
    change decide (((J z : Ω) : Configuration) ∈ C) = !(decide ((z : Configuration) ∈ C))
    have hz : ((J z : Ω) : Configuration) ∈ C ↔ (z : Configuration) ∉ C := by
      rw [hCH (J z), hHFlip (J z), hJJ z, hCH z]
    simp only [propext hz, decide_not]

theorem no_sumset_of_opposite_colors (h : ℕ → Bool)
    (opposite : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
        resolvedColor (p+p) h = !(resolvedColor (p.map (fun n => 2*n)) h)) :
    ¬ ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, h (w i + w j) = color := by
  rintro ⟨w, hw, _, color, hSum⟩
  obtain ⟨q, hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let p := q.map w
  have hp : (p : Filter ℕ) ≤ atTop := free_map q hq w (tendsto_atTop_mono hw.id_le tendsto_id)
  have hRange : ∀ᶠ n in p, n ∈ Set.range w := show ∀ᶠ n in q, w n ∈ Set.range w from
    Eventually.of_forall fun n => ⟨n, rfl⟩
  have hSquare : ∀ᶠ n in ((p + p : Ultrafilter ℕ) : Filter ℕ), h n = color :=
    (Ultrafilter.eventually_add p p (fun n => h n = color)).mpr (hRange.mono fun i hi =>
      hRange.mono fun j hj => by
        obtain ⟨i, rfl⟩ := hi
        obtain ⟨j, rfl⟩ := hj
        exact hSum i j)
  have hDouble : ∀ᶠ n in p.map (fun n => 2*n), h n = color :=
    show ∀ᶠ n in p, h (2*n) = color from hRange.mono fun n hn => by
      obtain ⟨i, rfl⟩ := hn
      simpa only [two_mul] using hSum i i
  have hRead (r : Ultrafilter ℕ) (hr : ∀ᶠ n in r, h n = color) :
      resolvedColor r h = color := by
    obtain ⟨n, h1, h2⟩ := ((resolvedColor_eventual r h).and hr).exists
    exact h1.symm.trans h2
  have contra := opposite p hp
  rw [hRead _ hSquare, hRead _ hDouble] at contra
  cases color <;> simp at contra

/-- Reduction to the step-two case of Hindman's admissible partition theorem. -/
theorem owings_of_even_progression_sumsets
    (hindman : ∀ h : ℕ → Bool,
      (∀ R : ℕ, ∃ r : ℕ, 0 < r ∧ Even r ∧ ∀ i ≤ R, h (r + 2*i) = true) →
      ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
        ∃ color : Bool, ∀ i j, h (w i + w j) = color)
    (b : ℕ → Bool) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, b (w i + w j) = color := by
  by_contra bad
  obtain ⟨h, hThick, hOpposite⟩ := exists_recolored_counterexample b bad
  apply no_sumset_of_opposite_colors h hOpposite
  apply hindman
  intro R
  obtain ⟨k, hk, hkBlock⟩ := hThick (2*R + 1) 1
  let r := 2*((k+1)/2)
  have hkr : k ≤ r ∧ r ≤ k + 1 := by dsimp [r]; omega
  refine ⟨r, by omega, ⟨(k+1)/2, by unfold r; omega⟩, ?_⟩
  intro i hi
  have offsetBound : r + 2*i - k ≤ 2*R + 1 := by omega
  have offsetSum : k + (r + 2*i - k) = r + 2*i := by omega
  simpa only [offsetSum] using hkBlock (r + 2*i - k) offsetBound

theorem owings_set_sum_of_even_progression_sumsets
    (hindman : ∀ h : ℕ → Bool,
      (∀ R : ℕ, ∃ r : ℕ, 0 < r ∧ Even r ∧ ∀ i ≤ R, h (r + 2*i) = true) →
      ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
        ∃ color : Bool, ∀ i j, h (w i + w j) = color)
    (color : ℕ → Fin 2) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ A + A, ∀ m ∈ A + A, color n = color m := by
  let encode : Fin 2 → Bool := fun x => decide (x = 1)
  have hEncode : Injective encode := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [encode]
  obtain ⟨w, hw, _, col, hwcol⟩ := owings_of_even_progression_sumsets hindman (encode ∘ color)
  refine ⟨Set.range w, Set.infinite_range_of_injective hw.injective, ?_⟩
  intro n hn m hm
  obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := Set.mem_add.mp hn
  obtain ⟨a, ⟨k, rfl⟩, b, ⟨l, rfl⟩, rfl⟩ := Set.mem_add.mp hm
  exact hEncode ((hwcol i j).trans (hwcol k l).symm)

end Owings
