import OwingsSelection

open Filter

namespace Owings

/-- A common limiting colour for doubles and two successive filter limits
    yields an infinite monochromatic sumset after the affine sampling. -/
theorem affine_sumset_of_agreement
    (b : ℕ → Bool) (c : ℤ → Bool)
    (hbc : ∀ t : ℤ, 0 ≤ t → c t = b (2*t.toNat))
    (p : Filter ℕ) [NeBot p] (hp : p ≤ atTop)
    (s : ℕ) (hs : 0 < s) (r : ℤ) (color : Bool)
    (hshift : ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in p, c ((s : ℤ)*((x : ℤ)+(y : ℤ))+r) = color)
    (hdouble : ∀ᶠ (x : ℕ) in p, c ((s : ℤ)*((x : ℤ)+(x : ℤ))+r) = color) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∀ i j, b (w i + w j) = color := by
  let A : Set ℕ := {n | c ((s : ℤ)*(n : ℤ)+r) = color}
  have hAshift : ∀ᶠ x in p, ∀ᶠ y in p, x+y ∈ A := by
    simpa only [A, Set.mem_ofPred_eq, Nat.cast_add] using hshift
  have hAdouble : ∀ᶠ x in p, x+x ∈ A := by
    simpa only [A, Set.mem_ofPred_eq, Nat.cast_add] using hdouble
  obtain ⟨v, hm, _, hsum⟩ := increasing_sumset_of_eventually p hp A hAshift hAdouble
  let start := (1-r).toNat
  let u (n : ℕ) : ℤ := 2*(s : ℤ)*(v (start+n) : ℤ)+r
  have hu (n : ℕ) : 0 < u n := by
    have hv : start ≤ v (start+n) := (Nat.le_add_right _ _).trans (hm.id_le (start+n))
    have hv' : (start : ℤ) ≤ (v (start+n) : ℤ) := by exact_mod_cast hv
    have hr : 1-r ≤ (start : ℤ) := by
      by_cases hh : 0 ≤ (1-r)
      · simp only [start, Int.toNat_of_nonneg hh, le_refl]
      · have hn : 0 ≤ (start : ℤ) := by positivity
        omega
    have hss : (1:ℤ) ≤ (s:ℤ) := by omega
    have hs' := mul_le_mul_of_nonneg_right hss (by positivity : 0 ≤ (v (start+n) : ℤ))
    dsimp [u]
    linarith
  have hcast (n : ℕ) : ((u n).toNat : ℤ) = u n := Int.toNat_of_nonneg (hu n).le
  have hpos (n : ℕ) : 0 < (u n).toNat := by
    have hh : 0 < ((u n).toNat : ℤ) := hcast n ▸ hu n
    exact_mod_cast hh
  refine ⟨fun n => (u n).toNat, ?_, hpos, ?_⟩
  · intro i j hij
    have hj : (v (start+i) : ℤ) < (v (start+j) : ℤ) := by
      exact_mod_cast hm (Nat.add_lt_add_left hij start)
    have hprod := mul_lt_mul_of_pos_left hj (by positivity : 0 < 2*(s : ℤ))
    have hm' : u i < u j := by dsimp [u]; linarith
    change (u i).toNat < (u j).toNat
    have hatt : ((u i).toNat : ℤ) < ((u j).toNat : ℤ) := by simpa only [hcast] using hm'
    exact_mod_cast hatt
  · intro i j
    let t := (s : ℤ)*((v (start+i) : ℤ)+(v (start+j) : ℤ))+r
    have he : u i + u j = 2*t := by dsimp [u, t]; ring
    have ht : 0 ≤ t := by have := hu i; have := hu j; omega
    have hb := hsum (start+i) (start+j)
    simp only [A, Set.mem_ofPred_eq, Nat.cast_add] at hb
    have he' : (u i).toNat+(u j).toNat = 2*t.toNat := by
      have hcast' : ((u i).toNat : ℤ)+((u j).toNat : ℤ) = 2*(t.toNat : ℤ) := by
        simpa only [hcast, Int.toNat_of_nonneg ht] using he
      exact_mod_cast hcast'
    exact he'.symm ▸ ((hbc t ht).symm.trans hb)

end Owings
