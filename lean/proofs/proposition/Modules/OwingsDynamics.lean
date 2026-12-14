import OwingsAffine
import OwingsCoding
import OwingsUltrafilterColor

namespace Owings

open Filter Function Set
open scoped Topology
local instance : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup

abbrev step : Configuration → Configuration := translate 1

theorem iterate_step (n : ℕ) (x : Configuration) :
    step^[n] x = translate (n : ℤ) x := by
  induction n generalizing x with
  | zero =>
    funext i t
    simp [translate]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i t
    simp only [step, translate, Nat.cast_succ]
    congr 1
    omega

theorem step_continuous : Continuous step := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro t
  exact (continuous_apply (t + 1)).comp (continuous_apply i)

theorem complement_continuous : Continuous complement := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro t
  exact continuous_of_discreteTopology.comp
    ((continuous_apply t).comp (continuous_apply i))

theorem complement_involutive : Involutive complement := by
  intro x
  funext i t
  simp [complement]

theorem complement_no_fixed (x : Configuration) : complement x ≠ x := by
  intro h
  have hi := congrFun (congrFun h ⟨1, 0, by decide⟩) 0
  cases h' : x ⟨1, 0, by decide⟩ 0 <;> simp_all [complement]

theorem orbitLimit_step_color (p : Ultrafilter ℕ) (x : Configuration) (i : AffineIndex)
    (t : ℤ) :
    orbitLimit step p x i t = resolvedColor p (fun n => (step^[n] x) i t) := by
  let read : Configuration → Bool := fun z => z i t
  have readContinuous : Continuous read := (continuous_apply t).comp (continuous_apply i)
  have hLimit := (readContinuous.tendsto (orbitLimit step p x)).comp (orbitLimit_tendsto step p x)
  have hSingleton : IsOpen ({read (orbitLimit step p x)} : Set Bool) :=
    isOpen_discrete _
  have h1 : ∀ᶠ n in (p : Filter ℕ), (step^[n] x) i t = orbitLimit step p x i t :=
    hLimit.eventually (hSingleton.mem_nhds (mem_singleton _))
  obtain ⟨n, hn, hn'⟩ :=
    (h1.and (resolvedColor_eventual p (fun n => (step^[n] x) i t))).exists
  exact hn.symm.trans hn'

theorem doubling_orbitLimit (p : Ultrafilter ℕ) (c : ℤ → Bool) :
    doubling (orbitLimit step p (sampling c)) =
      orbitLimit step (p.map (fun n => 2*n)) (sampling c) := by
  symm
  apply ultrafilter_extend_eq_iff.mpr
  change Tendsto (fun n => step^[n] (sampling c)) (↑(p.map (fun n => 2*n))) _
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
  have hEq : (fun n : ℕ => step^[2*n] (sampling c)) =
      doubling ∘ (fun n : ℕ => step^[n] (sampling c)) := by
    funext n
    rw [comp_apply, iterate_step, iterate_step, doubling_translate,
      doubling_fixes_sampling, Nat.cast_mul, Nat.cast_ofNat]
  change Tendsto (fun n : ℕ => step^[2*n] (sampling c)) (p : Filter ℕ) _
  rw [hEq]
  exact (doubling_continuous.tendsto _).comp (orbitLimit_tendsto step p (sampling c))

theorem affine_opposite_orbitLimit
    (b : ℕ → Bool) (c : ℤ → Bool) (hbc : ∀ t : ℤ, 0 ≤ t → c t = b (2*t.toNat))
    (bad : ¬ ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, b (w i + w j) = color)
    (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    orbitLimit step (p+p) (sampling c) =
      complement (orbitLimit step (p.map (fun n => 2*n)) (sampling c)) := by
  funext i t
  unfold complement
  rw [orbitLimit_step_color, orbitLimit_step_color]
  have hRead : (fun n : ℕ => (step^[n] (sampling c)) i t) =
      fun n : ℕ => c ((i.slope : ℤ) * (n : ℤ) + ((i.slope : ℤ) * t + i.residue)) := by
    funext n
    rw [iterate_step]
    unfold translate sampling
    congr 1
    ring
  rw [hRead]
  exact resolvedColor_opposite b c hbc bad p hp i.slope
    (Nat.pos_of_ne_zero (by have := i.valid; omega)) _

end Owings
