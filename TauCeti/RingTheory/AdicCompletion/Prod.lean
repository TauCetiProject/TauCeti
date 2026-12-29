/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Ideal.Prod
import TauCeti.LinearAlgebra.SModEq.Basic

/-!
# The adic completion of a product of two rings

Let `S` and `T` be `R`-algebras with ideals `I` and `J`. The completion of `S × T` at the product
ideal `I × J` is the product of the completions of `S` and `T`, as an `R`-algebra
(`AdicCompletion.prodEquiv`). No finiteness is assumed of the ideals.
-/

public section

namespace AdicCompletion

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  (I : Ideal S) (J : Ideal T)

variable (R) in
/-- The two components of an element of the completion of a product of rings. -/
private noncomputable def toProd :
    AdicCompletion (I.prod J) (S × T) →ₐ[R] AdicCompletion I S × AdicCompletion J T :=
  (mapₐ (AlgHom.fst R S T) (Ideal.prod_le_comap_fst R I J)).prod
    (mapₐ (AlgHom.snd R S T) (Ideal.prod_le_comap_snd R I J))

private theorem toProd_bijective : Function.Bijective (toProd R I J) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ext_evalₐ fun n ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩
  · obtain ⟨⟨s, t⟩, hst⟩ := Ideal.Quotient.mk_surjective (evalₐ (I.prod J) n x)
    rw [toProd, AlgHom.prod_apply, Prod.mk_eq_zero] at hx
    have h₁ := congrArg (evalₐ I n) hx.1
    have h₂ := congrArg (evalₐ J n) hx.2
    rw [evalₐ_mapₐ, ← hst, Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h₁ h₂
    rw [map_zero, ← hst, Ideal.Quotient.eq_zero_iff_mem, Ideal.prod_pow, Ideal.mem_prod]
    exact ⟨by simpa using h₁, by simpa using h₂⟩
  · obtain ⟨a, rfl⟩ := mk_surjective I S y
    obtain ⟨b, rfl⟩ := mk_surjective J T z
    refine ⟨mk _ _ (AdicCauchySequence.mk _ _ (fun n ↦ (a n, b n)) fun n ↦ ?_),
      Prod.ext (ext_evalₐ fun n ↦ ?_) (ext_evalₐ fun n ↦ ?_)⟩
    · have ha := a.property n.le_succ
      have hb := b.property n.le_succ
      rw [SModEq.ideal_smul_top_iff_sub_mem] at ha hb ⊢
      rw [Ideal.prod_pow, Ideal.mem_prod, Prod.fst_sub, Prod.snd_sub]
      exact ⟨ha, hb⟩
    · simp [toProd]
    · simp [toProd]

variable (R) in
/-- The completion of `S × T` at the product ideal `I × J` is the product of the completions of `S`
at `I` and of `T` at `J`. Its components are the maps induced by the two projections. -/
noncomputable def prodEquiv :
    AdicCompletion (I.prod J) (S × T) ≃ₐ[R] AdicCompletion I S × AdicCompletion J T :=
  .ofBijective (toProd R I J) (toProd_bijective I J)

/-- The components of `prodEquiv` are the maps of completions induced by the projections. -/
theorem prodEquiv_apply (x : AdicCompletion (I.prod J) (S × T)) :
    prodEquiv R I J x = (mapₐ (AlgHom.fst R S T) (Ideal.prod_le_comap_fst R I J) x,
      mapₐ (AlgHom.snd R S T) (Ideal.prod_le_comap_snd R I J) x) :=
  (rfl)

/-- `prodEquiv` extends the identity of `S × T`. -/
@[simp]
theorem prodEquiv_of (x : S × T) :
    prodEquiv R I J (of _ _ x) = (of I S x.1, of J T x.2) := by
  simp [prodEquiv_apply]

/-- The inverse of `prodEquiv` extends the identity of `S × T`. -/
@[simp]
theorem prodEquiv_symm_of (s : S) (t : T) :
    (prodEquiv R I J).symm (of I S s, of J T t) = of _ _ (s, t) := by
  rw [AlgEquiv.symm_apply_eq, prodEquiv_of]

end AdicCompletion
