import Mathlib

namespace Owings

structure AffineIndex where
  slope : ℕ
  residue : ℕ
  valid : residue < slope

abbrev Configuration := AffineIndex → ℤ → Bool

def sampling (c : ℤ → Bool) : Configuration :=
  fun i t => c ((i.slope : ℤ) * t + i.residue)

def translate (shift : ℤ) (x : Configuration) : Configuration :=
  fun i t => x i (t+shift)

def complement (x : Configuration) : Configuration :=
  fun i t => !(x i t)

def doubledIndex (i : AffineIndex) (parity : ℤ) : AffineIndex where
  slope := 2 * i.slope
  residue := i.slope * (parity % 2).toNat + i.residue
  valid := by
    have hi := i.valid
    have hm : (parity % 2).toNat < 2 := by omega
    have ha : (parity % 2).toNat = 0 ∨ (parity % 2).toNat = 1 := by omega
    rcases ha with h | h <;> simp [h] <;> omega

def doubling (x : Configuration) : Configuration :=
  fun i t => x (doubledIndex i t) (t/2)

theorem doubling_continuous : Continuous doubling := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro t
  exact (continuous_apply (t/2)).comp (continuous_apply (doubledIndex i t))

theorem doubling_fixes_sampling (c : ℤ → Bool) : doubling (sampling c) = sampling c := by
  funext i t
  unfold doubling sampling doubledIndex
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega : 0 ≤ t%2)]
  congr 1
  have he := Int.mul_ediv_add_emod t 2
  linear_combination (i.slope : ℤ) * he

theorem doubling_translate (a : ℤ) (x : Configuration) :
    doubling (translate a x) = translate (2*a) (doubling x) := by
  funext i t
  have hm : (t + 2*a) % 2 = t % 2 := by omega
  have hd : (t + 2*a) / 2 = t/2 + a := by omega
  have hi : doubledIndex i (t+2*a) = doubledIndex i t := by simp [doubledIndex, hm]
  simp [doubling, translate, hi, hd]

theorem doubling_complement (x : Configuration) :
    doubling (complement x) = complement (doubling x) := rfl

end Owings
