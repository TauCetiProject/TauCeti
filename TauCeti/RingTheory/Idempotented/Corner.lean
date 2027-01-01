/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import TauCeti.RingTheory.Idempotents.Corner.Inclusion
public import TauCeti.RingTheory.Idempotents.Module
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.RingTheory.Idempotents.Corner.Simple

/-!
# Corners of modules over a nonunital algebra

Let `H` be a nonunital algebra over a commutative semiring `A`, for instance an idempotented
algebra, and let `e` be an idempotent of `H`. A module `M` over `H` is a module over the unitization
`A ⊕ H`. The corner ring `eHe` of `H` is also the corner of the unitization at `e`, because
`e (a + h) e = a e + e h e`. So the piece `eM` is a module over the unital algebra `eHe`, and the
results on corners of modules over unital rings apply. Over rings, if `M` is simple, then `eM` is
zero or a simple `eHe`-module, and a nonzero `eM` determines `M`.

If `f` is a second idempotent with `e f = e = f e`, then `eM` is contained in `fM`, and the
inclusion is compatible with the inclusion `eHe → fHf`.

## Main definitions

* `IsIdempotentElem.cornerInrEquiv`: the corner `eHe` of `H` is the corner of the unitization.
* `IsIdempotentElem.instModuleCornerInrSmulTop`: the module `eM` over `eHe`.

## Main results

* `TauCeti.inr_smul_top_le_inr_smul_top`: `eM` is contained in `fM` if `e` is a right multiple
  of `f`.
* `IsIdempotentElem.isSimpleModule_corner_inr_smul_top`: for simple `M`, a nonzero `eM` is a simple
  `eHe`-module.
* `IsIdempotentElem.nonempty_linearEquiv_of_corner_inr`: simple modules with isomorphic nonzero
  pieces are isomorphic.
* `IsIdempotentElem.cornerInclusion_smul_inclusion`: compatibility with enlarging `e`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), Theorem 1 and its proof, pp. 179-180.
-/

public section

open Unitization
open scoped Pointwise

/-- If `e` is a right multiple of `f` in a nonunital algebra `H`, then `eM` is contained in `fM`
for every `H`-module `M`. -/
theorem TauCeti.inr_smul_top_le_inr_smul_top {A H S M : Type*} [CommSemiring A]
    [NonUnitalSemiring H] [Module A H] [IsScalarTower A H H] [SMulCommClass A H H] [Semiring S]
    [AddCommMonoid M] [Module (Unitization A H) M] [Module S M]
    [SMulCommClass (Unitization A H) S M] {e f a : H} (h : f * a = e) :
    (e : Unitization A H) • (⊤ : Submodule S M) ≤ (f : Unitization A H) • ⊤ :=
  Submodule.smul_top_le_smul_top_of_dvd (.intro (a : Unitization A H) (by rw [← inr_mul, h]))

namespace IsIdempotentElem

section Semiring

variable {A H : Type*} [CommSemiring A] [NonUnitalSemiring H] [Module A H] [IsScalarTower A H H]
  [SMulCommClass A H H] {e f : H} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)

variable (A) in
/-- The inclusion of `H` in its unitization, on corners. -/
private def cornerInrAlgHom : he.Corner →ₐ[A] (IsIdempotentElem.inr A he).Corner :=
  .mk' (he.cornerMap (IsIdempotentElem.inr A he) (inrNonUnitalAlgHom A H).toNonUnitalRingHom
    (by simp)) fun a x ↦ Subtype.ext <| by simp

private theorem val_cornerInrAlgHom_apply (x : he.Corner) :
    (cornerInrAlgHom A he x).val = (x.val : Unitization A H) :=
  -- `AlgHom.mk'` keeps the underlying function, by definition (`AlgHom.coe_mk'`)
  he.val_cornerMap ..

private theorem cornerInrAlgHom_bijective : Function.Bijective (cornerInrAlgHom A he) := by
  refine ⟨he.cornerMap_injective _ _ inr_injective, fun x ↦
    ⟨he.compress x.val.snd, Subtype.ext ?_⟩⟩
  -- an element of the corner of the unitization has scalar part zero
  have h0 : x.val.fst = 0 := by
    rw [← (IsIdempotentElem.inr A he).mul_corner_val x, fst_mul, fst_inr, zero_mul]
  rw [val_cornerInrAlgHom_apply, val_compress, inr_mul, inr_mul, inr_snd_of_fst_eq_zero h0,
    mul_corner_val, corner_val_mul]

variable (A) in
/-- **The corner `eHe` of a nonunital algebra `H` is the corner at `e` of its unitization.** -/
noncomputable def cornerInrEquiv :
    he.Corner ≃ₐ[A] (IsIdempotentElem.inr A he).Corner :=
  .ofBijective (cornerInrAlgHom A he) he.cornerInrAlgHom_bijective

@[simp]
theorem val_cornerInrEquiv_apply (x : he.Corner) :
    (he.cornerInrEquiv A x).val = (x.val : Unitization A H) :=
  he.val_cornerInrAlgHom_apply x

@[simp]
theorem inr_val_cornerInrEquiv_symm_apply (x : (IsIdempotentElem.inr A he).Corner) :
    (((he.cornerInrEquiv A).symm x).val : Unitization A H) = x.val := by
  rw [← val_cornerInrEquiv_apply, AlgEquiv.apply_symm_apply]

section Module

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module (Unitization A H) M] [Module S M]
  [SMulCommClass (Unitization A H) S M]

/-- **The piece `eM` of a module over a nonunital algebra `H` is a module over the corner `eHe`**,
which acts by restricting the action of `H`. -/
noncomputable instance instModuleCornerInrSmulTop :
    Module he.Corner ↥((e : Unitization A H) • (⊤ : Submodule S M)) :=
  Module.compHom _ (he.cornerInrEquiv A : he.Corner →+* (IsIdempotentElem.inr A he).Corner)

/-- The action of `eHe` on `eM` is that of the corner of the unitization, through
`IsIdempotentElem.cornerInrEquiv`. -/
theorem corner_smul_eq_cornerInrEquiv_smul (b : he.Corner)
    (x : ↥((e : Unitization A H) • (⊤ : Submodule S M))) : b • x = he.cornerInrEquiv A b • x :=
  (rfl)

@[simp]
theorem coe_corner_inr_smul (b : he.Corner)
    (x : ↥((e : Unitization A H) • (⊤ : Submodule S M))) :
    ((b • x : ↥((e : Unitization A H) • (⊤ : Submodule S M))) : M) =
      (b.val : Unitization A H) • (x : M) := by
  rw [corner_smul_eq_cornerInrEquiv_smul, Corner.coe_smul, val_cornerInrEquiv_apply]

instance instSMulCommClassCornerInrSmulTop :
    SMulCommClass he.Corner S ↥((e : Unitization A H) • (⊤ : Submodule S M)) :=
  ⟨fun b s x ↦ Subtype.ext <| by simp [smul_comm]⟩

instance instIsScalarTowerCornerInrSmulTop [Module A M] [IsScalarTower A (Unitization A H) M] :
    IsScalarTower A he.Corner ↥((e : Unitization A H) • (⊤ : Submodule A M)) :=
  ⟨fun a b x ↦ Subtype.ext <| by simp⟩

/-- **Enlarging the idempotent.** If `e f = e = f e`, the inclusion of `eM` in `fM` is compatible
with the inclusion of `eHe` in `fHf`. -/
theorem cornerInclusion_smul_inclusion (hef : e * f = e) (hfe : f * e = e) (b : he.Corner)
    (x : ↥((e : Unitization A H) • (⊤ : Submodule S M))) :
    he.cornerInclusion A hf hef hfe b •
        Submodule.inclusion (TauCeti.inr_smul_top_le_inr_smul_top hfe) x =
      Submodule.inclusion (TauCeti.inr_smul_top_le_inr_smul_top (S := S) (M := M) hfe) (b • x) :=
  Subtype.ext <| by simp

end Module

end Semiring

section IsSimpleModule

variable {A H S M N : Type*} [CommRing A] [NonUnitalRing H] [Module A H] [IsScalarTower A H H]
  [SMulCommClass A H H] [Ring S] [AddCommGroup M] [Module (Unitization A H) M] [Module S M]
  [SMulCommClass (Unitization A H) S M] [AddCommGroup N] [Module (Unitization A H) N] [Module S N]
  [SMulCommClass (Unitization A H) S N] {e : H} (he : IsIdempotentElem e)

/-- **The piece `eM` of a simple module is simple.** If `M` is a simple module over a nonunital
algebra `H` and `eM` is nonzero, then `eM` is a simple module over the corner `eHe`. -/
theorem isSimpleModule_corner_inr_smul_top [IsSimpleModule (Unitization A H) M]
    (h : (e : Unitization A H) • (⊤ : Submodule S M) ≠ ⊥) :
    IsSimpleModule he.Corner ↥((e : Unitization A H) • (⊤ : Submodule S M)) := by
  let σ : he.Corner →+* (IsIdempotentElem.inr A he).Corner := he.cornerInrEquiv A
  have : RingHomSurjective σ := ⟨(he.cornerInrEquiv A).surjective⟩
  let l : ↥((e : Unitization A H) • (⊤ : Submodule S M)) →ₛₗ[σ]
      ↥((e : Unitization A H) • (⊤ : Submodule S M)) :=
    { AddMonoidHom.id _ with map_smul' := he.corner_smul_eq_cornerInrEquiv_smul }
  exact (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).2
    ((IsIdempotentElem.inr A he).isSimpleModule_corner_smul_top h)

/-- For a simple module `M`, the piece `eM` is a simple `eHe`-module exactly when it is nonzero. -/
theorem isSimpleModule_corner_inr_smul_top_iff [IsSimpleModule (Unitization A H) M] :
    IsSimpleModule he.Corner ↥((e : Unitization A H) • (⊤ : Submodule S M)) ↔
      (e : Unitization A H) • (⊤ : Submodule S M) ≠ ⊥ :=
  ⟨fun _ ↦ Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial he.Corner _),
    he.isSimpleModule_corner_inr_smul_top⟩

/-- **A simple module is determined by a nonzero piece.** Two simple modules over a nonunital
algebra `H` whose pieces at an idempotent `e` are nonzero and isomorphic over `eHe` are isomorphic
over `H`. -/
theorem nonempty_linearEquiv_of_corner_inr [IsSimpleModule (Unitization A H) M]
    [IsSimpleModule (Unitization A H) N] (h : (e : Unitization A H) • (⊤ : Submodule S M) ≠ ⊥)
    (φ : ↥((e : Unitization A H) • (⊤ : Submodule S M)) ≃ₗ[he.Corner]
      ↥((e : Unitization A H) • (⊤ : Submodule S N))) :
    Nonempty (M ≃ₗ[Unitization A H] N) :=
  (IsIdempotentElem.inr A he).nonempty_linearEquiv_of_corner h
    { φ with
      map_smul' b x := by
        obtain ⟨b, rfl⟩ := (he.cornerInrEquiv A).surjective b
        simp [← corner_smul_eq_cornerInrEquiv_smul] }

end IsSimpleModule

end IsIdempotentElem
