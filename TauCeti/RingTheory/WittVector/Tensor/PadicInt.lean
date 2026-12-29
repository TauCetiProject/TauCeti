/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.WittVector.BaseChange
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Regular.ReductionMod
import TauCeti.RingTheory.WittVector.Defs

/-!
# Base change of Witt vectors from `ℤ_p`

Let `B` and `C` be perfect `𝔽_p`-algebras, and let `Λ` be a `W(B)`-algebra. The map
`C → B ⊗ C` induces a map `Λ ⊗_{ℤ_p} W(C) → Λ ⊗_{W(B)} W(B ⊗ C)`. This is the case `W₀ = ℤ_p`,
`k = 𝔽_p` of `WittVector.tensorBaseChange`, whose compatibilities hold automatically: `ℤ_p` has only
one ring homomorphism to the Witt vectors of a perfect ring of characteristic `p`. The algebra `C`
may be zero, as the ring of locally constant functions on the empty space is.

* `WittVector.padicIntBaseChange`: this map, with its values on pure tensors in
  `WittVector.padicIntBaseChange_tmul`.
* `WittVector.isSMulReductionMod_comp_padicIntBaseChange`: it is an isomorphism modulo `p`, in the
  sense that reductions modulo `p` of its target restrict to reductions modulo `p` of its source.

## Provenance

Adapted from `src/Lib/PadicComparison/Primitive/Periods.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`), where `C` is a ring of locally constant functions.
-/

public section

open TauCeti
open scoped TensorProduct

namespace WittVector

variable (p : ℕ) [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The zeroth coordinate of the image of `w : ℤ_p` in `W(A)` is the image in `A` of the reduction
of `w` modulo `p`. -/
private theorem algebraMap_constantCoeff_fromPadicInt {A : Type*} [CommRing A] [CharP A p]
    [PerfectRing A p] [Algebra (ZMod p) A] [Algebra ℤ_[p] (𝕎 A)] (w : ℤ_[p]) :
    algebraMap (ZMod p) A (constantCoeff (fromPadicInt p w)) =
      (algebraMap ℤ_[p] (𝕎 A) w).coeff 0 := by
  rw [TauCeti.WittVector.algebraMap_eq_padicIntHom p A, TauCeti.WittVector.coeff_padicIntHom,
    constantCoeff_apply, RingHom.ext_zmod (algebraMap (ZMod p) A) (ZMod.castHom dvd_rfl A)]

variable {B C : Type*} [CommRing B] [CharP B p] [PerfectRing B p] [Algebra (ZMod p) B]
  [Algebra ℤ_[p] (WittVector p B)] [CommRing C] [PerfectRing C p] [Algebra (ZMod p) C]
  [Algebra ℤ_[p] (WittVector p C)] [Algebra (WittVector p B) (WittVector p (B ⊗[ZMod p] C))]
  (hW : ∀ r, algebraMap (WittVector p B) (WittVector p (B ⊗[ZMod p] C)) r =
    WittVector.map (algebraMap B _) r)

include hW in
/-- The two maps `ℤ_p → W(B ⊗ C)`, through `W(C)` and through `W(B)`, agree. -/
theorem map_includeRight_algebraMap_padicInt (w : ℤ_[p]) :
    WittVector.map
        (Algebra.TensorProduct.includeRight (R := ZMod p) (A := B) (B := C)).toRingHom
        (algebraMap ℤ_[p] (𝕎 C) w) =
      algebraMap (𝕎 B) (𝕎 (B ⊗[ZMod p] C)) (algebraMap ℤ_[p] (𝕎 B) w) := by
  rcases subsingleton_or_nontrivial (B ⊗[ZMod p] C) with _ | _
  · exact Subsingleton.elim _ _
  have : Nontrivial C :=
    (Algebra.TensorProduct.includeRight (R := ZMod p) (A := B) (B := C)).toRingHom.domain_nontrivial
  have : CharP C p := charP_of_ringHom_of_prime (algebraMap (ZMod p) C) p
  have : CharP (B ⊗[ZMod p] C) p := charP_of_ringHom_of_prime (algebraMap B (B ⊗[ZMod p] C)) p
  rw [hW, TauCeti.WittVector.algebraMap_eq_padicIntHom p B,
    TauCeti.WittVector.algebraMap_eq_padicIntHom p C, TauCeti.WittVector.map_padicIntHom,
    TauCeti.WittVector.map_padicIntHom]

variable (Λ : Type*) [CommRing Λ] [Algebra (WittVector p B) Λ] [Algebra ℤ_[p] Λ]
  [IsScalarTower ℤ_[p] (WittVector p B) Λ]

/-- The base change `Λ ⊗_{ℤ_p} W(C) → Λ ⊗_{W(B)} W(B ⊗ C)`. -/
noncomputable def padicIntBaseChange :
    Λ ⊗[ℤ_[p]] 𝕎 C →ₗ[Λ] Λ ⊗[𝕎 B] 𝕎 (B ⊗[ZMod p] C) :=
  (tensorBaseChange p (map_includeRight_algebraMap_padicInt p hW)).toLinearMap

/-- `padicIntBaseChange` sends `l ⊗ w` to `l ⊗ W(C → B ⊗ C)(w)`. -/
@[simp]
theorem padicIntBaseChange_tmul (l : Λ) (w : 𝕎 C) :
    padicIntBaseChange p hW Λ (l ⊗ₜ w) =
      l ⊗ₜ WittVector.map
        (Algebra.TensorProduct.includeRight (R := ZMod p) (A := B) (B := C)).toRingHom w :=
  tensorBaseChange_tmul ..

variable {Λ}

/-- Reductions modulo `p` of `Λ ⊗_{W(B)} W(B ⊗ C)` restrict to reductions modulo `p` of
`Λ ⊗_{ℤ_p} W(C)`. -/
theorem isSMulReductionMod_comp_padicIntBaseChange {Y : Type*} [AddCommGroup Y]
    {q : Λ ⊗[𝕎 B] 𝕎 (B ⊗[ZMod p] C) →+ Y} (hq : IsSMulReductionMod p q) :
    IsSMulReductionMod p (q ∘ padicIntBaseChange p hW Λ) := by
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 hq
  rcases subsingleton_or_nontrivial C with _ | _
  · have : Subsingleton (B ⊗[ZMod p] C) := inferInstance
    have : Subsingleton (𝕎 C) := inferInstance
    have : Subsingleton (𝕎 (B ⊗[ZMod p] C)) := inferInstance
    have : Subsingleton Y := hsurj.subsingleton
    exact isSMulReductionMod_of_subsingleton _ _
  have : CharP C p := charP_of_ringHom_of_prime (algebraMap (ZMod p) C) p
  let c := (constantCoeff (p := p) (R := ZMod p)).comp (fromPadicInt p)
  -- `ℤ_p` acts on `𝔽_p`-algebras through the zeroth coordinate, and `W(B)` acts on `B` and
  -- `B ⊗ C` in the same way.
  let : Algebra ℤ_[p] (ZMod p) := c.toAlgebra
  let : Algebra ℤ_[p] B := ((algebraMap (ZMod p) B).comp c).toAlgebra
  let : Algebra ℤ_[p] C := ((algebraMap (ZMod p) C).comp c).toAlgebra
  let : Algebra (𝕎 B) B := (constantCoeff (p := p) (R := B)).toAlgebra
  let : Algebra (𝕎 B) (B ⊗[ZMod p] C) := Algebra.compHom _ (constantCoeff (p := p) (R := B))
  have : IsScalarTower ℤ_[p] (ZMod p) B := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] (ZMod p) C := .of_algebraMap_eq' rfl
  have hB (x : 𝕎 B) : algebraMap (𝕎 B) B x = x.coeff 0 := rfl
  have : IsScalarTower ℤ_[p] (𝕎 B) B :=
    .of_algebraMap_eq fun w ↦ (algebraMap_constantCoeff_fromPadicInt p w).trans (hB _).symm
  exact (isSMulReductionMod_iff _ _).2 <|
    surjective_and_exact_comp_tensorBaseChange (k := ZMod p) p
      (map_includeRight_algebraMap_padicInt p hW) (surjective_frobenius B p)
      (ZMod.ringHom_surjective _) hB
      (coeff_zero_smul_of_algebraMap_eq_coeff_zero p (algebraMap_constantCoeff_fromPadicInt p))
      (coeff_zero_smul_of_algebraMap_eq_map p hW rfl) (surjective_frobenius C p) hsurj hexact

end WittVector
