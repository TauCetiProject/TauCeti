/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Projective
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Concatenation

/-!
# Left projectivity of cyclotomic quiver Hecke algebras over smaller ones

Let `R^Λₙ` be the cyclotomic quotient on `n` strands, with finitely many colours. Placing it on
the first `n` of `m ≥ n` strands makes `R^Λₘ` a left `R^Λₙ`-module. This file proves that the
module is finitely generated and projective. The anti-involution `ω` exchanges this module with
the corresponding right module, for which one-step projectivity is Kang–Kashiwara's Theorem 4.5
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_initialBlockModule`).

Consequently restriction of scalars from `R^Λₘ` to `R^Λₙ` preserves finitely generated projective
left modules. This is the input for the cyclotomic restriction functors `Eᵢ` to act on
Grothendieck groups of projectives.

Everything holds over every commutative coefficient ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Corollary 4.6.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n m : ℕ}

/-- With finitely many colours, `R^Λₘ` is finitely generated as a left module over the
cyclotomic algebra on its initial `n ≤ m` strands. -/
theorem finite_toModule_initialBlockMap (h : n ≤ m) :
    letI := (initialBlockMap P Λ n m h).toRingHom.toModule
    Module.Finite (CyclotomicQuiverHeckeAlgebra P n Λ) (CyclotomicQuiverHeckeAlgebra P m Λ) := by
  let _ := (initialBlockMap P Λ n m h).toRingHom.toModule
  have : IsScalarTower k (CyclotomicQuiverHeckeAlgebra P n Λ)
      (CyclotomicQuiverHeckeAlgebra P m Λ) := (initialBlockMap P Λ n m h).isScalarTower_compHom
  exact Module.Finite.of_restrictScalars_finite k _ _

/-- The one-strand step: `ω` carries the projective right module to the left module. -/
private theorem projective_toModule_initialBlockMap_succ (n : ℕ) :
    letI := (initialBlockMap P Λ n (n + 1) n.le_succ).toRingHom.toModule
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
  let _ := initialBlockModule P Λ n (n + 1) n.le_succ
  let _ := (initialBlockMap P Λ n (n + 1) n.le_succ).toRingHom.toModule
  have := projective_initialBlockModule P Λ n
  let σ := (reverseOpEquiv P n Λ).symm.toRingEquiv
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let e : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ ≃ₛₗ[RingHomClass.toRingHom σ]
      CyclotomicQuiverHeckeAlgebra P (n + 1) Λ :=
    { (reverseOpEquiv P (n + 1) Λ).toRingEquiv.toAddEquiv.trans opAddEquiv.symm with
      map_smul' := fun z x ↦ by
        simp [σ, MulAction.compHom_smul_def] }
  exact Module.Projective.of_equiv e

/-- **Left projectivity over the initial strands.** With finitely many colours, for `n ≤ m` the
algebra `R^Λₘ` is projective as a left `R^Λₙ`-module, the smaller algebra acting through the first
`n` strands. It holds over every commutative ring and for all parameters. This is the left-module
form of Kang–Kashiwara, Theorem 4.5, summed over all contents and iterated. -/
theorem projective_toModule_initialBlockMap (h : n ≤ m) :
    letI := (initialBlockMap P Λ n m h).toRingHom.toModule
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)
      (CyclotomicQuiverHeckeAlgebra P m Λ) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [initialBlockMap_self]
    exact inferInstanceAs (Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)
      (CyclotomicQuiverHeckeAlgebra P n Λ))
  | succ m hnm ih =>
    let _ := (initialBlockMap P Λ n m hnm).toRingHom.toModule
    let _ := (initialBlockMap P Λ m (m + 1) m.le_succ).toRingHom.toModule
    let _ := (initialBlockMap P Λ n (m + 1) (by omega)).toRingHom.toModule
    have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)
        (CyclotomicQuiverHeckeAlgebra P m Λ) (CyclotomicQuiverHeckeAlgebra P m Λ) :=
      ⟨fun z x y ↦ by simp [MulAction.compHom_smul_def, mul_assoc]⟩
    have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)
        (CyclotomicQuiverHeckeAlgebra P m Λ) (CyclotomicQuiverHeckeAlgebra P (m + 1) Λ) :=
      ⟨fun z x y ↦ by simp [MulAction.compHom_smul_def, mul_assoc]⟩
    have := projective_toModule_initialBlockMap_succ P Λ m
    exact .trans _ (CyclotomicQuiverHeckeAlgebra P m Λ) _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
