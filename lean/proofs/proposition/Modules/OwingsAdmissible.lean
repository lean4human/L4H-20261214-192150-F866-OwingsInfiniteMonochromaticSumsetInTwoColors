import OwingsAction
import OwingsSelection

namespace Owings

open Filter

def evenBlock (c : ℕ → Bool) (a length : ℕ) (color : Bool) : Prop :=
  ∀ i < length, c (2 * (a + i)) = color

/-- Diagonals beyond a uniform bound cannot have the color of the block in this window. -/
theorem evenBlock_transfer (c : ℕ → Bool)
    (bad : ¬ ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, c (w i + w j) = color)
    (color : Bool) :
    ∃ C : ℕ, ∀ a length x : ℕ, evenBlock c a length color →
      C < x → 2*a < x → x+C < 2*(a+length) → c (2*x) ≠ color := by
  classical
  by_contra failure
  push Not at failure
  choose a length x hx using failure
  obtain ⟨u, hu⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hxTop : Tendsto x atTop atTop := tendsto_atTop_mono (fun n => Nat.le_of_lt (hx n).2.1) tendsto_id
  let p := u.map x
  have hp : (p : Filter ℕ) ≤ atTop := free_map u hu x hxTop
  have hDiagonal : ∀ᶠ n in (p : Filter ℕ), n+n ∈ {k | c k = color} := by
    change ∀ᶠ n in (u : Filter ℕ), c (x n + x n) = color
    exact Eventually.of_forall fun n => by simpa only [two_mul] using (hx n).2.2.2.2
  have hParity : ∃ r : ℕ, ∀ᶠ n in (p : Filter ℕ), n % 2 = r := by
    have h : ∀ᶠ n in (p : Filter ℕ), n % 2 = 0 ∨ n % 2 = 1 :=
      Eventually.of_forall fun n => by omega
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨r, hr⟩ := hParity
  have hShift : ∀ᶠ m in (p : Filter ℕ), ∀ᶠ n in (p : Filter ℕ), m+n ∈ {k | c k = color} := by
    refine hr.mono fun m hm => ?_
    have hBound : ∀ᶠ C in (u : Filter ℕ), m ≤ C := hu (eventually_ge_atTop m)
    change ∀ᶠ C in (u : Filter ℕ), x C % 2 = r at hr
    change ∀ᶠ C in (u : Filter ℕ), c (m + x C) = color
    refine (hr.and hBound).mono fun C ⟨hParityC, hC⟩ => ?_
    obtain ⟨hBlock, _, hLow, hHigh, _⟩ := hx C
    have he : m + x C = 2 * ((m + x C) / 2) := by omega
    let i := (m + x C) / 2 - a C
    have hi : i < length C := by dsimp [i]; omega
    have hSum : m + x C = 2 * (a C + i) := by dsimp [i]; omega
    rw [hSum]
    exact hBlock i hi
  obtain ⟨w, hw, hwPositive, hwColor⟩ :=
    increasing_sumset_of_eventually (p : Filter ℕ) hp {k | c k = color} hShift hDiagonal
  exact bad ⟨w, hw, hwPositive, color, hwColor⟩

/-- The step-two case of the admissible partition theorem, following Appendix A. -/
theorem sumset_of_arbitrarily_late_even_blocks (c : ℕ → Bool)
    (blocks : ∀ length lower : ℕ, ∃ a ≥ lower, evenBlock c a length true) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, c (w i + w j) = color := by
  classical
  by_contra bad
  obtain ⟨Ctrue, transferTrue⟩ := evenBlock_transfer c bad true
  obtain ⟨Cfalse, transferFalse⟩ := evenBlock_transfer c bad false
  let L := Cfalse + 1
  let good := fun a => evenBlock c a L false
  have largeGood (t : ℕ) : ∃ a > t, good a := by
    obtain ⟨b, hb, hBlock⟩ := blocks (L + Ctrue + 1) (t + Ctrue + 1)
    refine ⟨2*b + 1, by omega, ?_⟩
    intro s hs
    have hne := transferTrue b (L+Ctrue+1) (2*b+1+s) hBlock (by omega)
      (by omega) (by omega)
    cases h : c (2*(2*b+1+s)) <;> simp_all
  have boundedGood (t : ℕ) :
      ∃ K a : ℕ, t + Cfalse < a ∧ a < K ∧ evenBlock c K (t+1) true ∧ good a ∧
        ∀ b < K, good b → b ≤ a := by
    obtain ⟨b, hbt, hGood⟩ := largeGood (t+Cfalse)
    obtain ⟨K, hK, hBlock⟩ := blocks (t+1) (b+1)
    let a := Nat.findGreatest good (K-1)
    have hba : b ≤ a := Nat.le_findGreatest (by omega) hGood
    have haK : a ≤ K-1 := Nat.findGreatest_le (K-1)
    exact ⟨K, a, by omega, by omega, hBlock,
      Nat.findGreatest_spec (by omega) hGood,
      fun j hj hGoodJ => Nat.le_findGreatest (by omega) hGoodJ⟩
  choose K a haLarge haSmall hKBlock haGood haMax using boundedGood
  let z := fun t => 2*a t + 1
  have hDiagonal (t s : ℕ) (hs : s < L) : c (2*(z t+s)) = true := by
    have hne := transferFalse (a t) L (z t+s) (haGood t) (by dsimp [z]; have := haLarge t; omega)
      (by dsimp [z]; omega) (by dsimp [z, L] at *; omega)
    cases h : c (2*(z t+s)) <;> simp_all
  obtain ⟨q, hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hCross (s : ℕ) (hs : s < L) :
      ∀ᶠ t in (q : Filter ℕ), ∀ᶠ u in (q : Filter ℕ), c (z t+z u+2*s) = false := by
    have hNone : ¬ (∀ᶠ t in (q : Filter ℕ), ∀ᶠ u in (q : Filter ℕ),
        c (z t+z u+2*s) = true) := by
      intro hTrue
      let p := q.map (fun t => z t+s)
      have hpTop : Tendsto (fun t => z t+s) atTop atTop :=
        tendsto_atTop_mono (fun t => by dsimp [z]; have := haLarge t; omega) tendsto_id
      have hp : (p : Filter ℕ) ≤ atTop := free_map q hq _ hpTop
      have hPair : ∀ᶠ t in (p : Filter ℕ), ∀ᶠ u in (p : Filter ℕ),
          t+u ∈ {v | c v = true} := by
        change ∀ᶠ t in (q : Filter ℕ), ∀ᶠ u in (q : Filter ℕ),
          c ((z t+s)+(z u+s)) = true
        simpa only [show ∀ t u, (z t+s)+(z u+s) = z t+z u+2*s by omega] using hTrue
      have hSelf : ∀ᶠ t in (p : Filter ℕ), t+t ∈ {v | c v = true} := by
        change ∀ᶠ t in (q : Filter ℕ), c ((z t+s)+(z t+s)) = true
        exact Eventually.of_forall fun t => by
          simpa only [two_mul] using hDiagonal t s hs
      obtain ⟨w, hw, hwPos, hwColor⟩ :=
        increasing_sumset_of_eventually (p : Filter ℕ) hp {v | c v = true} hPair hSelf
      exact bad ⟨w, hw, hwPos, true, hwColor⟩
    have hNot := q.eventually_not.mpr hNone
    refine hNot.mono fun t ht => ?_
    exact (q.eventually_not.mpr ht).mono fun u hu => Bool.eq_false_iff.mpr hu
  have hAll : ∀ᶠ t in (q : Filter ℕ), ∀ s ∈ Finset.range L,
      ∀ᶠ u in (q : Filter ℕ), c (z t+z u+2*s) = false :=
    (eventually_all_finset _).mpr fun s hs => hCross s (Finset.mem_range.mp hs)
  obtain ⟨t, ht⟩ := hAll.exists
  have hAllU := (eventually_all_finset (Finset.range L)).mpr ht
  have hTail : ∀ᶠ u in (q : Filter ℕ), a t + L + 1 ≤ u :=
    hq (eventually_ge_atTop _)
  obtain ⟨u, hu, huLarge⟩ := (hAllU.and hTail).exists
  let b := a t + a u + 1
  have hGoodB : good b := by
    intro s hs
    have he : 2*(b+s) = z t + z u + 2*s := by dsimp [b, z]; omega
    rw [he]
    exact hu s (Finset.mem_range.mpr hs)
  have hb : K u ≤ b := by
    by_contra hNot
    have hLe := haMax u b (by omega) hGoodB
    dsimp [b] at hLe
    omega
  have hbUpper : b - K u < u + 1 := by
    have hBefore := haSmall u
    dsimp [b]
    omega
  have hTrue : c (2*b) = true := by
    have h := hKBlock u (b - K u) hbUpper
    simpa only [Nat.add_sub_of_le hb] using h
  have hFalse := hGoodB 0 (by dsimp [L]; omega)
  simp only [Nat.add_zero] at hFalse
  rw [hTrue] at hFalse
  contradiction

theorem sumset_of_even_progression_blocks (c : ℕ → Bool)
    (given : ∀ R : ℕ, ∃ r : ℕ, 0 < r ∧ Even r ∧ ∀ i ≤ R, c (r+2*i) = true) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, c (w i + w j) = color := by
  apply sumset_of_arbitrarily_late_even_blocks c
  intro length lower
  obtain ⟨r, _, ⟨a, rfl⟩, hBlock⟩ := given (length+lower)
  refine ⟨a+lower, by omega, ?_⟩
  intro i hi
  have h := hBlock (lower+i) (by omega)
  have he : 2*(a+lower+i) = a+a+2*(lower+i) := by omega
  simpa only [he] using h

end Owings
