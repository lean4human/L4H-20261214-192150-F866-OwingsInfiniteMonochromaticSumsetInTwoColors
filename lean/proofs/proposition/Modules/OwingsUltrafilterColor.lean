import OwingsAffineSelection

namespace Owings

open Filter
local instance : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup
open scoped Classical in
noncomputable def resolvedColor (p : Ultrafilter ℕ) (f : ℕ → Bool) : Bool :=
  if ∀ᶠ n in p, f n = true then true else false

theorem resolvedColor_eventual (p : Ultrafilter ℕ) (f : ℕ → Bool) :
    ∀ᶠ n in p, f n = resolvedColor p f := by
  classical
  unfold resolvedColor
  split
  · assumption
  · rename_i h
    have hh : ∀ᶠ n in p, f n ≠ true := p.eventually_not.mpr h
    exact hh.mono (fun n hn => by cases hcase : f n <;> simp_all)

theorem resolvedColor_opposite
    (b : ℕ → Bool) (c : ℤ → Bool) (hbc : ∀ t : ℤ, 0 ≤ t → c t = b (2*t.toNat))
    (bad : ¬ ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ n, 0 < w n) ∧
      ∃ color : Bool, ∀ i j, b (w i + w j) = color)
    (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (s : ℕ) (hs : 0 < s) (r : ℤ) :
    let f (n : ℕ) := c ((s : ℤ)*(n : ℤ)+r)
    resolvedColor (p+p) f = !(resolvedColor (p.map (fun n => 2*n)) f) := by
  intro f
  have hne : resolvedColor (p+p) f ≠ resolvedColor (p.map (fun n => 2*n)) f := by
    intro heq
    let k := resolvedColor (p+p) f
    have hsum := (Ultrafilter.eventually_add p p (fun n => f n = k)).mp
      (resolvedColor_eventual (p+p) f)
    have hd : ∀ᶠ n in p, f (2*n) = k := by
      change ∀ᶠ n in p.map (fun n => 2*n), f n = k
      rw [show k = _ from heq]
      exact resolvedColor_eventual _ _
    have hshift : ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in p,
      c ((s : ℤ)*((x : ℤ)+(y : ℤ))+r) = k := by
      simpa only [f, Nat.cast_add] using hsum
    have hdouble : ∀ᶠ (x : ℕ) in p, c ((s : ℤ)*((x : ℤ)+(x : ℤ))+r) = k := by
      simpa only [two_mul, f, Nat.cast_add] using hd
    obtain ⟨w, hmono, hpos, hh⟩ :=
      affine_sumset_of_agreement b c hbc p hp s hs r k hshift hdouble
    exact bad ⟨w, hmono, hpos, k, hh⟩
  cases h₁ : resolvedColor (p+p) f <;>
    cases h₂ : resolvedColor (p.map (fun n => 2*n)) f <;> simp_all

end Owings
