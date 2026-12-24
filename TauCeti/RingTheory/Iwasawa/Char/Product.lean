/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
import TauCeti.Algebra.Module.LocalizedModule.Pi
import TauCeti.RingTheory.Finiteness.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Iwasawa.Char.Localization
import TauCeti.RingTheory.Localization.Pi

/-!
# Characteristic ideals of products

For modules `M i` over commutative rings `R i`, `charIdealProduct R M` is the intersection of
the inverse images of the component ideals under evaluation. A tuple belongs to it exactly
when each entry belongs to the corresponding characteristic ideal.

For a finite family of finitely generated modules over noetherian rings, the scalar action
determines which formula applies.

* With coordinatewise scalars, `charIdeal_pi_eq_charIdealProduct` identifies the characteristic
  ideal of the product module over the product ring with `charIdealProduct R M`.
* If all rings are the same ring `A` and each module is torsion, `charIdeal_pi` computes the
  characteristic ideal for the diagonal action of `A` as the product of the component ideals.

A finite complete orthogonal family of idempotents splits a module into the images of its
members. For a finitely generated torsion module over a noetherian commutative ring `S` on which
the idempotents act `S`-linearly, `CompleteOrthogonalIdempotents.charIdeal_eq_prod_smul_top`
multiplies the characteristic ideals of these images.

The componentwise convention for split characters follows J. Rodrigues Jacinto and C. Williams,
*An introduction to p-adic L-functions*, Lemma 13.4 and Definition 13.5, p. 190.
-/

public section

namespace TauCeti.Iwasawa

variable {ι : Type*}

section

variable (R : ι → Type*) [∀ i, CommRing (R i)] (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]

/-- The characteristic ideal of a family in the product ring, obtained by imposing the
characteristic ideal condition at each coordinate. -/
noncomputable def charIdealProduct : Ideal (∀ i, R i) :=
  Ideal.pi fun i ↦ charIdeal (R i) (M i)

variable {R M}

/-- The product characteristic ideal is the Cartesian product of the characteristic ideals. -/
theorem charIdealProduct_eq_pi :
    charIdealProduct R M = Ideal.pi fun i ↦ charIdeal (R i) (M i) := (rfl)

/-- A tuple belongs to the product characteristic ideal exactly when each entry belongs to
the characteristic ideal of its component. -/
@[simp↓]
theorem mem_charIdealProduct_iff {x : ∀ i, R i} :
    x ∈ charIdealProduct R M ↔ ∀ i, x i ∈ charIdeal (R i) (M i) := by
  rw [charIdealProduct_eq_pi, Ideal.mem_pi]

/-- The product characteristic ideal is the intersection of the inverse images of the
component ideals under evaluation. -/
theorem charIdealProduct_eq_iInf_comap_evalRingHom :
    charIdealProduct R M = ⨅ i, (charIdeal (R i) (M i)).comap (Pi.evalRingHom R i) := by
  ext
  simp only [mem_charIdealProduct_iff, Ideal.mem_iInf, Ideal.mem_comap, Pi.evalRingHom_apply]

/-- Projection recovers the characteristic ideal of the selected component. -/
@[simp↓]
theorem map_evalRingHom_charIdealProduct (i : ι) :
    (charIdealProduct R M).map (Pi.evalRingHom R i) = charIdeal (R i) (M i) := by
  rw [charIdealProduct_eq_pi, Ideal.map_evalRingHom_pi]

/-- A family of zero modules has unit characteristic ideal in the product ring. -/
@[simp]
theorem charIdealProduct_of_subsingleton [∀ i, Subsingleton (M i)] :
    charIdealProduct R M = ⊤ := by
  ext
  simp

/-- Componentwise linear equivalences preserve the product characteristic ideal. -/
theorem charIdealProduct_congr {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module (R i) (N i)] (e : ∀ i, M i ≃ₗ[R i] N i) :
    charIdealProduct R M = charIdealProduct R N := by
  simp only [charIdealProduct_eq_pi, fun i ↦ (e i).charIdeal_eq]

/-- For cyclic components given by nonzero equations over unique factorization
domains, the tuple of equations generates the product characteristic ideal. -/
@[simp]
theorem charIdealProduct_quotient_span_singleton
    [∀ i, UniqueFactorizationMonoid (R i)] {f : ∀ i, R i} (hf : ∀ i, f i ≠ 0) :
    charIdealProduct R (fun i ↦ R i ⧸ Ideal.span {f i}) = Ideal.span {f} := by
  rw [charIdealProduct_eq_pi, ← Ideal.pi_span]
  apply congrArg Ideal.pi
  funext i
  exact charIdeal_quotient_span_singleton (hf i)

/-- With coordinatewise scalars, the characteristic ideal of a finite product of finitely
generated modules over noetherian rings is the Cartesian product of their characteristic
ideals. -/
theorem charIdeal_pi_eq_charIdealProduct [Finite ι] [∀ i, IsNoetherianRing (R i)]
    [∀ i, Module.Finite (R i) (M i)] :
    charIdeal (∀ i, R i) (∀ i, M i) = charIdealProduct R M := by
  classical
  -- Restricting scalars along evaluation gives the coordinatewise action on the product.
  let _ : ∀ j, Module (∀ k, R k) (M j) := fun j ↦ Module.compHom (M j) (Pi.evalRingHom R j)
  have : Module.Finite (∀ j, R j) (∀ j, M j) := .pi'
  rw [charIdealProduct_eq_pi, ← Ideal.map_id (charIdeal (∀ j, R j) (∀ j, M j))]
  refine Ideal.map_eq_pi_of_map_evalRingHom _ _ _ fun i ↦ ?_
  rw [RingHom.comp_id]
  -- Evaluation at i localizes both the scalar ring and the module at the same idempotent.
  let _ := (Pi.evalRingHom R i).toAlgebra
  have := IsScalarTower.of_compHom (∀ j, R j) (R i) (M i)
  have := Pi.isLocalization_away_single (B := R) i
  have := Pi.isLocalizedModule_away_single (R := R) M i
  let S := Submonoid.powers (Pi.single i 1 : ∀ j, R j)
  have h := IsLocalizedModule.isBaseChange S (R i) (LinearMap.proj (φ := M) i)
  simpa only [RingHom.algebraMap_toAlgebra] using
    (charIdeal_localization (R i) S (M := ∀ j, M j)).symm.trans h.equiv.charIdeal_eq

end

variable {A : Type*} [CommRing A] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module A (M i)] [IsNoetherianRing A] [∀ i, Module.Finite A (M i)]

/-- With diagonal scalars, the characteristic ideal of a finite product of finitely generated
torsion modules over a noetherian ring is the product of their characteristic ideals. -/
theorem charIdeal_pi [Fintype ι] (hM : ∀ i, Module.IsTorsion A (M i)) :
    charIdeal A (∀ i, M i) = ∏ i, charIdeal A (M i) := by
  simp only [charIdeal_def]
  rw [← (Module.IsTorsion.pi hM).charDivisor_torsion_eq, charDivisor_torsion_pi]
  simp only [(hM _).charDivisor_torsion_eq]
  rw [Finsupp.prod_finsetSum_index (fun _ ↦ pow_zero _) fun _ ↦ pow_add _]

end TauCeti.Iwasawa

open TauCeti.Iwasawa
open scoped Pointwise

/-- For a finitely generated torsion module over a noetherian commutative ring `S`, the
characteristic ideal is the product of the ideals of the images `e i • M` of a finite complete
orthogonal family of idempotents `e` in a semiring acting on `M` by `S`-linear maps. -/
theorem CompleteOrthogonalIdempotents.charIdeal_eq_prod_smul_top {R S M ι : Type*} [Semiring R]
    [CommRing S] [IsNoetherianRing S] [AddCommGroup M] [Module S M] [Module.Finite S M]
    [Module R M] [SMulCommClass R S M] [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hM : Module.IsTorsion S M) :
    charIdeal S M = ∏ i, charIdeal S ↥(e i • (⊤ : Submodule S M)) := by
  rw [(he.smulTopPiEquiv (S := S) (M := M)).charIdeal_eq]
  exact charIdeal_pi fun i ↦ hM.of_injective (e i • (⊤ : Submodule S M)).subtype_injective
