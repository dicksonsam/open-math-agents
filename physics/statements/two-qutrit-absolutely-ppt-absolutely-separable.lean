import Mathlib

/-!
Formal statement of the physics problem two-qutrit-absolutely-ppt-absolutely-separable:
Are absolutely PPT two-qutrit states absolutely separable?
https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable

A density matrix `ρ` on `ℂ³ ⊗ ℂ³` is *absolutely separable* if `U * ρ * Uᴴ` is separable
for every unitary `U` on `ℂ³ ⊗ ℂ³`, and *absolutely PPT* if `U * ρ * Uᴴ` has positive
partial transpose for every such `U`. By Hildebrand (2007), the absolutely PPT property
for `3 ⊗ 3` states is equivalently characterized by the positive semidefiniteness of two
explicit `3 × 3` linear matrix inequalities in the ordered spectrum `λ₁ ≥ ⋯ ≥ λ₉ ≥ 0`.

References:
- R. Hildebrand, *Positive partial transpose from spectra*, Phys. Rev. A 76, 052325 (2007),
  https://arxiv.org/abs/quant-ph/0502170
- N. Johnston, *Separability from spectrum for qubit-qudit states*, Phys. Rev. A 88, 062330 (2013),
  https://arxiv.org/abs/1309.2006
- N. Wang, L. Chen, and Z. Song, arXiv:2603.20717 (2026)

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main
stays `sorry`: people review the statement word by word before any proof counts.
Written by @dicksonsam.
-/

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

open scoped BigOperators ComplexOrder Matrix

/-- A single-qutrit density matrix on `ℂ³`: positive semidefinite (hence Hermitian) with
trace `1`. -/
def IsQutritState (σ : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- A two-qutrit density matrix on `ℂ³ ⊗ ℂ³`: positive semidefinite (hence Hermitian) with
trace `1`. -/
def IsTwoQutritState (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose on the second qutrit of an operator on `ℂ³ ⊗ ℂ³`:
`(partialTranspose M) (i₁, j₁) (i₂, j₂) = M (i₁, j₂) (i₂, j₁)`. -/
def partialTranspose (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

/-- A two-qutrit operator has positive partial transpose (PPT) if its partial transpose is
positive semidefinite. -/
def IsPPT (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A two-qutrit state is *separable* if it can be written as a finite convex combination of
product states `σₖ ⊗ τₖ` on `ℂ³ ⊗ ℂ³`. -/
def IsSeparable (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → Matrix (Fin 3) (Fin 3) ℂ),
    (∀ k, 0 ≤ p k) ∧
    (∑ k, p k = 1) ∧
    (∀ k, IsQutritState (σ k) ∧ IsQutritState (τ k)) ∧
    ρ = ∑ k, ((p k : ℂ) • Matrix.kronecker (σ k) (τ k))

/-- A two-qutrit state `ρ` is *absolutely PPT* if `U * ρ * Uᴴ` has positive partial transpose
for every unitary `U` on `ℂ³ ⊗ ℂ³`. -/
def IsAbsolutelyPPT (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ, IsPPT (U * ρ * Uᴴ)

/-- A two-qutrit state `ρ` is *absolutely separable* if `U * ρ * Uᴴ` is separable for every
unitary `U` on `ℂ³ ⊗ ℂ³`. -/
def IsAbsolutelySeparable (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ, IsSeparable (U * ρ * Uᴴ)

/-- Every absolutely PPT density matrix on `ℂ³ ⊗ ℂ³` is absolutely separable. -/
theorem main :
    ∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsTwoQutritState ρ → IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
