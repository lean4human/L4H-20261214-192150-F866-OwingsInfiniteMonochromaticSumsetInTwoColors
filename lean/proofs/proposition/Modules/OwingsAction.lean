import Mathlib
import OwingsIdempotent

namespace Owings

open Filter Function
open scoped Topology
local instance : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

noncomputable def orbitLimit (T : X → X) (p : Ultrafilter ℕ) (x : X) : X :=
  Ultrafilter.extend (fun n => T^[n] x) p

theorem orbitLimit_tendsto (T : X → X) (p : Ultrafilter ℕ) (x : X) :
    Tendsto (fun n => T^[n] x) (p : Filter ℕ) (𝓝 (orbitLimit T p x)) :=
  ultrafilter_extend_eq_iff.mp rfl

theorem orbitLimit_continuous (T : X → X) (x : X) :
    Continuous (fun p => orbitLimit T p x) := continuous_ultrafilter_extend _

theorem orbitLimit_add (T : X → X) (hT : Continuous T) (p q : Ultrafilter ℕ) (x : X) :
    orbitLimit T (p+q) x = orbitLimit T p (orbitLimit T q x) := by
  apply ultrafilter_extend_eq_iff.mpr
  apply tendsto_nhds.mpr
  intro U hU hx
  have hp := (tendsto_nhds.mp (orbitLimit_tendsto T p (orbitLimit T q x))) U hU hx
  apply (Ultrafilter.eventually_add p q _).2
  filter_upwards [hp] with n hn
  have ht := ((hT.iterate n).tendsto (orbitLimit T q x)).comp (orbitLimit_tendsto T q x)
  have hh := (tendsto_nhds.mp ht) U hU hn
  change (∀ᶠ m in (q : Filter ℕ), (T^[n] ∘ fun k => T^[k] x) m ∈ U) at hh
  simpa only [Function.comp_apply, Function.iterate_add_apply] using hh

theorem orbitLimit_commute (T J : X → X) (hJ : Continuous J) (h : Function.Commute J T)
    (p : Ultrafilter ℕ) (x : X) :
    orbitLimit T p (J x) = J (orbitLimit T p x) := by
  apply ultrafilter_extend_eq_iff.mpr
  have ht := (hJ.tendsto (orbitLimit T p x)).comp (orbitLimit_tendsto T p x)
  have he (n : ℕ) : T^[n] (J x) = J (T^[n] x) := (h.iterate_right n).symm x
  change Tendsto (fun n => T^[n] (J x)) (p : Filter ℕ) (𝓝 (J (orbitLimit T p x)))
  simpa only [Function.comp_def, he] using ht

theorem free_add_right (p q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) :
    ((p+q : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
  have h : Tendsto id ((p + q : Ultrafilter ℕ) : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro n
    apply (Ultrafilter.eventually_add p q _).mpr
    have hqTail : ∀ᶠ k in (q : Filter ℕ), n ≤ k := hq (eventually_ge_atTop n)
    exact Eventually.of_forall (fun m => hqTail.mono (fun k hk => by simpa only [id_eq] using (show n ≤ m + k by omega)))
  simpa only [Filter.Tendsto, Filter.map_id] using h

theorem continuous_add_right (q : Ultrafilter ℕ) :
    Continuous (fun p : Ultrafilter ℕ => p + q) := by
  change @Continuous _ _ _ (TopologicalSpace.generateFrom (ultrafilterBasis ℕ)) _
  rw [continuous_generateFrom_iff]
  rintro _ ⟨s, rfl⟩
  convert ultrafilter_isOpen_basic {n : ℕ | {m : ℕ | n + m ∈ s} ∈ q} using 1
  ext p
  exact Ultrafilter.eventually_add p q _

theorem free_set_isClosed : IsClosed {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ atTop} := by
  have hSet : {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ atTop} =
      ⋂ N : ℕ, {p : Ultrafilter ℕ | Set.Ici N ∈ p} := by
    ext p
    rw [Set.mem_iInter]
    exact atTop_basis.ge_iff.trans (by simp)
  rw [hSet]
  exact isClosed_iInter fun N => ultrafilter_isClosed_basic (Set.Ici N)

theorem free_map (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    (p.map f : Filter ℕ) ≤ atTop :=
  (Filter.map_mono hp).trans hf

theorem free_parity_decomposition (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∃ e : ℕ, e < 2 ∧ p.map (fun n => e + 2 * n) = q := by
  have hDiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.mpr fun n => (eventually_ge_atTop (2 * n)).mono ?_
    intro k hk
    omega
  have hParity : ∀ᶠ n in (q : Filter ℕ), n % 2 = 0 ∨ n % 2 = 1 :=
    Eventually.of_forall fun n => by omega
  suffices ∃ e : ℕ, e < 2 ∧ ∀ᶠ n in (q : Filter ℕ), n % 2 = e by
    obtain ⟨e, he, hqE⟩ := this
    refine ⟨q.map (fun n => n / 2), free_map q hq _ hDiv, e, he, ?_⟩
    rw [Ultrafilter.map_map]
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map]
    conv_rhs => rw [← Filter.map_id (f := (q : Filter ℕ))]
    apply Filter.map_congr
    exact hqE.mono fun n hn => by
      change e + 2 * (n / 2) = n
      omega
  rcases Ultrafilter.eventually_or.mp hParity with h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩

theorem orbitLimit_map_add (T : X → X) (hT : Continuous T) (a : ℕ)
    (f : ℕ → ℕ) (p : Ultrafilter ℕ) (x : X) :
    orbitLimit T (p.map (fun n => a + f n)) x = T^[a] (orbitLimit T (p.map f) x) := by
  apply ultrafilter_extend_eq_iff.mpr
  change Tendsto (fun n => T^[n] x) (↑(p.map (fun n => a + f n))) _
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
  have hf := orbitLimit_tendsto T (p.map f) x
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff] at hf
  simpa only [Function.comp_def, Function.iterate_add_apply] using
    ((hT.iterate a).tendsto _).comp hf

theorem orbitLimit_mem_closed (T : X → X) (p : Ultrafilter ℕ) (x : X) {M : Set X}
    (hM : IsClosed M) (hOrbit : ∀ n : ℕ, T^[n] x ∈ M) :
    orbitLimit T p x ∈ M :=
  hM.mem_of_tendsto (orbitLimit_tendsto T p x) (Eventually.of_forall hOrbit)

theorem exists_free_idempotent_for_closed_orbit (T : X → X) (hT : Continuous T) (x : X)
    (M : Set X) (hM : IsClosed M) (hInv : Set.MapsTo T M M)
    (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) (hqM : orbitLimit T q x ∈ M) :
    ∃ e : Ultrafilter ℕ, (e : Filter ℕ) ≤ atTop ∧ orbitLimit T e x ∈ M ∧ e + e = e := by
  let S := {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ atTop} ∩ (fun p => orbitLimit T p x) ⁻¹' M
  have hClosed : IsClosed S := free_set_isClosed.inter (hM.preimage (orbitLimit_continuous T x))
  obtain ⟨e, ⟨heFree, heM⟩, he⟩ :=
    exists_idempotent_in_compact_add_subsemigroup continuous_add_right S
      ⟨q, hq, hqM⟩ hClosed.isCompact (by
        intro a ha b hb
        refine ⟨free_add_right a b hb.1, ?_⟩
        change orbitLimit T (a + b) x ∈ M
        rw [orbitLimit_add T hT]
        exact orbitLimit_mem_closed T a _ hM fun n => (hInv.iterate n) hb.2)
  exact ⟨e, heFree, heM, he⟩

theorem orbitLimit_range (T : X → X) (x : X) :
    Set.range (fun p => orbitLimit T p x) = closure (Set.range (fun n : ℕ => T^[n] x)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact orbitLimit_mem_closed T p x isClosed_closure
      fun n => subset_closure ⟨n, rfl⟩
  · apply closure_minimal _ (isCompact_range (orbitLimit_continuous T x)).isClosed
    rintro _ ⟨n, rfl⟩
    exact ⟨pure n, ultrafilter_extend_pure (fun m => T^[m] x) n⟩

theorem mem_omegaLimit_iff_free_orbitLimit (T : X → X) (x y : X) :
    y ∈ omegaLimit (atTop : Filter ℕ) (fun n => T^[n]) {x} ↔
      ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧ orbitLimit T p x = y := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_ultrafilter]
  exact exists_congr (fun _ => and_congr_right' ultrafilter_extend_eq_iff.symm)

theorem omegaLimit_complement_image (T J : X → X) (hT : Continuous T)
    (hJT : Function.Commute J T) (hJJ : Function.Involutive J) (x : X)
    (opposite : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      orbitLimit T (p + p) x = J (orbitLimit T (p.map (fun n => 2 * n)) x)) :
    J '' omegaLimit (atTop : Filter ℕ) (fun n => T^[n]) {x} =
      omegaLimit (atTop : Filter ℕ) (fun n => T^[n]) {x} := by
  let Ω := omegaLimit (atTop : Filter ℕ) (fun n => T^[n]) {x}
  have hSubset : J '' Ω ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (mem_omegaLimit_iff_free_orbitLimit T x y).mp hy
    obtain ⟨p, hp, e, _, rfl⟩ := free_parity_decomposition q hq
    apply (mem_omegaLimit_iff_free_orbitLimit T x _).mpr
    refine ⟨(p + p).map (fun n => e + n), free_map _ (free_add_right p p hp) _
      (tendsto_atTop_mono (fun n => Nat.le_add_left n e) tendsto_id), ?_⟩
    have hShift := orbitLimit_map_add T hT e id (p + p) x
    rw [orbitLimit_map_add T hT e (fun n => 2 * n), (hJT.iterate_right e) _,
      ← opposite p hp]
    simpa only [id_eq, Ultrafilter.map_id] using hShift
  apply hSubset.antisymm
  intro y hy
  exact ⟨J y, hSubset ⟨y, hy, rfl⟩, hJJ y⟩

omit [T2Space X] in
theorem exists_minimal_forward_subsystem (T : X → X) (hT : Continuous T) (S : Set X)
    (hS : IsClosed S) (hNonempty : S.Nonempty) (hInv : Set.MapsTo T S S) :
    ∃ M ⊆ S, M.Nonempty ∧ IsClosed M ∧ Set.MapsTo T M M ∧
      ∀ y ∈ M, closure (Set.range (fun n : ℕ => T^[n] y)) = M := by
  let candidates := {M : Set X | M.Nonempty ∧ IsClosed M ∧ Set.MapsTo T M M}
  obtain ⟨M, hMS, hM⟩ := zorn_superset_nonempty candidates (by
    intro c hc hChain hNonempty
    have : Nonempty c := hNonempty.to_subtype
    have hClosed : ∀ u ∈ c, IsClosed u := fun u hu => (hc hu).2.1
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter hClosed, ?_⟩, fun u hu => Set.sInter_subset_of_mem hu⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (by
          intro u hu v hv
          rcases eq_or_ne u v with rfl | hne
          · exact ⟨u, hu, Set.Subset.rfl, Set.Subset.rfl⟩
          rcases hChain hu hv hne with huv | hvu
          · exact ⟨u, hu, Set.Subset.rfl, huv⟩
          · exact ⟨v, hv, hvu, Set.Subset.rfl⟩)
        (fun u hu => (hc hu).1)
        (fun u hu => (hClosed u hu).isCompact) hClosed
    · intro y hy
      apply Set.mem_sInter.mpr
      intro u hu
      exact (hc hu).2.2 (Set.mem_sInter.mp hy u hu)) S ⟨hNonempty, hS, hInv⟩
  obtain ⟨hMNonempty, hMClosed, hMInv⟩ := hM.prop
  refine ⟨M, hMS, hMNonempty, hMClosed, hMInv, ?_⟩
  intro y hy
  let orbit := Set.range (fun n : ℕ => T^[n] y)
  have hOrbit : Set.MapsTo T orbit orbit := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' T n y⟩
  have hCloseInv : Set.MapsTo T (closure orbit) (closure orbit) := by
    intro z hz
    exact map_mem_closure hT hz hOrbit
  have hCloseM : closure orbit ⊆ M :=
    closure_minimal (Set.range_subset_iff.mpr fun n => (hMInv.iterate n) hy) hMClosed
  exact hCloseM.antisymm (hM.le_of_le
    ⟨⟨y, subset_closure ⟨0, rfl⟩⟩, isClosed_closure, hCloseInv⟩ hCloseM)

/-- The disjointness argument of Proposition 3.6, for the abstract orbit system. -/
theorem minimal_disjoint_complement (T J doubling : X → X) (hT : Continuous T)
    (hJ : Continuous J) (hJT : Function.Commute J T) (hJJ : Function.Involutive J)
    (hJFixed : ∀ y, J y ≠ y) (hDoublingJ : Function.Commute doubling J) (x : X)
    (opposite : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      orbitLimit T (p + p) x = J (doubling (orbitLimit T p x)))
    (M : Set X) (hM : IsClosed M) (hInv : Set.MapsTo T M M)
    (hMinimal : ∀ y ∈ M, closure (Set.range (fun n : ℕ => T^[n] y)) = M)
    (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) (hqM : orbitLimit T q x ∈ M) :
    Disjoint M (J '' M) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨y, hy, rfl⟩
  have hImage : J '' M ⊆ M := by
    rintro u ⟨v, hv, rfl⟩
    rw [← hMinimal y hy, ← orbitLimit_range T y] at hv
    obtain ⟨w, rfl⟩ := hv
    rw [← orbitLimit_commute T J hJ hJT]
    exact orbitLimit_mem_closed T w (J y) hM (fun n => (hInv.iterate n) hz)
  obtain ⟨e, heFree, heM, heIdem⟩ :=
    exists_free_idempotent_for_closed_orbit T hT x M hM hInv q hq hqM
  have heJ : J (orbitLimit T e x) ∈ M := hImage ⟨_, heM, rfl⟩
  rw [← hMinimal _ heM, ← orbitLimit_range] at heJ
  obtain ⟨s, hs⟩ := heJ
  exact complement_not_accessible_from_idempotent (orbitLimit T) x J doubling
    (fun p : Ultrafilter ℕ => (p : Filter ℕ) ≤ atTop)
    (orbitLimit_add T hT) hJJ hJFixed (orbitLimit_commute T J hJ hJT)
    hDoublingJ opposite e heFree heIdem s (free_add_right s e heFree) hs

end Owings
