import Mathlib

namespace Owings

/-- Algebraic contradiction used in Proposition 3.6 of
    Huang, Lian, Shao, Xiao, Xu and Zhang. -/
theorem complement_not_accessible_from_idempotent {S X : Type*} [Add S]
    (act : S → X → X) (c : X) (complement doubling : X → X) (P : S → Prop)
    (action : ∀ p q x, act (p+q) x = act p (act q x))
    (involution : Function.Involutive complement)
    (no_fixed : ∀ x, complement x ≠ x)
    (action_complement : ∀ p x, act p (complement x) = complement (act p x))
    (doubling_complement : ∀ x, doubling (complement x) = complement (doubling x))
    (opposite : ∀ p, P p → act (p+p) c = complement (doubling (act p c)))
    (e : S) (he : P e) (idempotent : e+e=e)
    (s : S) (hs : P (s+e)) :
    act s (act e c) ≠ complement (act e c) := by
  intro transfer
  let y := act e c
  have hy : act e y = y := by
    dsimp only [y]
    rw [← action, idempotent]
  have hy' : y = complement (doubling y) := by
    simpa only [idempotent, y] using opposite e he
  have hDy : doubling y = complement y := by
    calc
      doubling y = complement (complement (doubling y)) := (involution _).symm
      _ = complement y := congrArg complement hy'.symm
  have hDcomp : doubling (complement y) = y := by
    rw [doubling_complement, hDy, involution]
  have hq : act (s+e) c = complement y := by
    rw [action]
    exact transfer
  have hsquare : act ((s+e)+(s+e)) c = y := by
    rw [action, hq, action, action_complement e, hy, action_complement s, transfer, involution]
  have hcontra := opposite (s+e) hs
  rw [hsquare, hq, hDcomp] at hcontra
  exact no_fixed _ hcontra.symm

end Owings
