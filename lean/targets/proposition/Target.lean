import Mathlib

def ContainsVincularTwoThreeOneFour {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i₁ i₂ i₃ i₄ : Fin n,
    i₂.val = i₁.val + 1 ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
      π i₃ < π i₁ ∧ π i₁ < π i₂ ∧ π i₂ < π i₄

def ContainsVincularOneTwoThreeFour {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i₁ i₂ i₃ i₄ : Fin n,
    i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
      π i₁ < π i₂ ∧ π i₂ < π i₃ ∧ π i₃ < π i₄

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    Nat.card {π : Equiv.Perm (Fin n) // ¬ ContainsVincularTwoThreeOneFour π} =
      Nat.card {π : Equiv.Perm (Fin n) // ¬ ContainsVincularOneTwoThreeFour π}
