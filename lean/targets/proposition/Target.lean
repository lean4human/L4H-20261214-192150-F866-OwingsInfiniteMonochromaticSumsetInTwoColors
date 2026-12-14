import Mathlib

open Pointwise

def wishpool_target_prop : Prop :=
  ∀ (color : ℕ → Fin 2), ∃ (A : Set ℕ),
    A.Infinite ∧ ∀ n ∈ (A + A), ∀ m ∈ (A + A), color n = color m
