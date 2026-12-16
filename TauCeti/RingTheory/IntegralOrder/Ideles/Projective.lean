/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Ideles.PicardGroup

/-!
# Finite ideles modulo scalars

For a commutative order `Λ` in an `F`-algebra `E`, pass from finite ideles to their quotient
by the finite ideles of the base field. For a quadratic field this is the finite idelic
version of the covering `Eˣ → Eˣ / Fˣ`. The base ideles are expressed in the same completion
model using the order `⊥ : Subalgebra A F`.

If `Pic A` is trivial (in particular for `A = ℤ`), scalar ideles are products of principal
ideles and units of the completed order. Thus the Picard class descends through this
covering. `TauCeti.OrderIdeles.projectiveQuotientEquivPic` identifies the quotient by the
images of the principal and unit subgroups with the Picard group of the original order.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019),
  §§2.4.3–2.4.4.
-/

public section
noncomputable section

open IsDedekindDomain TensorProduct Submodule

namespace TauCeti.OrderIdeles

open IntegralOrder

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

section Scalars

variable {E : Type*} [Ring E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {Λ : Subalgebra A E}

private theorem mapsTo_scalar_units (v : HeightOneSpectrum A) :
    Set.MapsTo (Units.map (Algebra.TensorProduct.map
      (AlgHom.id (v.adicCompletionIntegers F) (v.adicCompletionIntegers F))
      (IsScalarTower.toAlgHom A F E)).toMonoidHom)
      ((⊥ : Subalgebra A F).baseChange (v.adicCompletionIntegers F)).toSubmonoid.units
      (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
  let S := v.adicCompletionIntegers F
  let f := Algebra.TensorProduct.map (AlgHom.id S S) (IsScalarTower.toAlgHom A F E)
  have h : (⊥ : Subalgebra A F).baseChange S ≤ (Λ.baseChange S).comap f := by
    rw [Subalgebra.baseChange_bot]
    exact bot_le
  intro x hx
  simp only [SetLike.mem_coe, Submonoid.mem_units_iff, Subsemiring.mem_toSubmonoid,
    Subalgebra.mem_toSubsemiring] at hx
  simpa [Submonoid.mem_units_iff, ← map_inv, f] using And.intro (h hx.1) (h hx.2)

variable (F Λ) in
/-- The homomorphism from the finite ideles of the base field given by scalar inclusion. -/
def scalar : FiniteIdeles F (⊥ : Subalgebra A F) →* FiniteIdeles F Λ :=
  RestrictedProduct.mapAlongMonoidHom _ _ (fun v ↦ v) Filter.tendsto_id
    (fun v : HeightOneSpectrum A ↦ Units.map (Algebra.TensorProduct.map
      (AlgHom.id (v.adicCompletionIntegers F) (v.adicCompletionIntegers F))
      (IsScalarTower.toAlgHom A F E)).toMonoidHom)
    (.of_forall mapsTo_scalar_units)

/-- The component of a scalar idele is obtained by extending the scalar map to the completion. -/
@[simp]
theorem coe_scalar_apply (α : FiniteIdeles F (⊥ : Subalgebra A F)) (v : HeightOneSpectrum A) :
    (scalar F Λ α v : v.adicCompletionIntegers F ⊗[A] E) =
      Algebra.TensorProduct.map (AlgHom.id (v.adicCompletionIntegers F) _)
        (IsScalarTower.toAlgHom A F E) (α v) := by
  simp [scalar]

/-- A scalar principal idele is principal with the image of its generator. -/
theorem scalar_principal (hΛ : span F (Λ : Set E) = ⊤) (b : Fˣ) :
    scalar F Λ (principal F ⊥ isOrder_bot.span_eq_top b) =
      principal F Λ hΛ (Units.map (algebraMap F E).toMonoidHom b) := by
  refine RestrictedProduct.ext _ _ fun v ↦ Units.ext ?_
  simp [Algebra.TensorProduct.map_tmul]

/-- An everywhere integral unit of the base field acts by local units of every order. -/
theorem scalar_mem_unitIdeles {α : FiniteIdeles F (⊥ : Subalgebra A F)}
    (hα : α ∈ unitIdeles F ⊥) : scalar F Λ α ∈ unitIdeles F Λ :=
  mem_unitIdeles.mpr fun v ↦ mapsTo_scalar_units v (mem_unitIdeles.mp hα v)

end Scalars

variable {E : Type*} [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {Λ : Subalgebra A E} [Subsingleton (CommRing.Pic A)]

/-- Over a base of class number one, the Picard class is independent of the scalar lift. -/
@[simp]
theorem toPic_scalar (hΛ : span F (Λ : Set E) = ⊤) (α : FiniteIdeles F (⊥ : Subalgebra A F)) :
    toPic hΛ (scalar F Λ α) = 1 := by
  have e := CommRing.Pic.mapRingEquiv
    (Algebra.botEquivOfInjective (IsFractionRing.injective A F)).toRingEquiv
  have hα : α ∈ (toPic isOrder_bot.span_eq_top).ker :=
    MonoidHom.mem_ker.mpr (e.injective (Subsingleton.elim _ _))
  rw [ker_toPic, Subgroup.mem_sup_of_normal_right] at hα
  obtain ⟨_, ⟨b, rfl⟩, u, hu, rfl⟩ := hα
  rw [map_mul, scalar_principal hΛ, map_mul, toPic_principal, one_mul]
  exact toPic_eq_one_of_mem_unitIdeles hΛ (scalar_mem_unitIdeles hu)

/-- After dividing finite ideles by base-field scalars, dividing by the images of the
principal ideles and the local units still gives the Picard group of the order. -/
def projectiveQuotientEquivPic (hΛ : IsOrder F Λ) :
    (FiniteIdeles F Λ ⧸ (scalar F Λ).range) ⧸
      ((principal F Λ hΛ.span_eq_top).range ⊔ unitIdeles F Λ).map
        (QuotientGroup.mk' (scalar F Λ).range) ≃* CommRing.Pic Λ :=
  (QuotientGroup.quotientQuotientEquivQuotient _ _ (by
    rw [← ker_toPic]
    rintro _ ⟨α, rfl⟩
    exact MonoidHom.mem_ker.mpr (toPic_scalar _ α))).trans (quotientEquivPic hΛ)

/-- One can compute the class using any finite idele lifting the projective representative. -/
@[simp]
theorem projectiveQuotientEquivPic_mk_mk (hΛ : IsOrder F Λ) (α : FiniteIdeles F Λ) :
    projectiveQuotientEquivPic hΛ (QuotientGroup.mk (QuotientGroup.mk α)) =
      toPic hΛ.span_eq_top α := by
  rw [projectiveQuotientEquivPic, MulEquiv.trans_apply,
    QuotientGroup.quotientQuotientEquivQuotient_apply_mk, quotientEquivPic_mk]

end TauCeti.OrderIdeles
