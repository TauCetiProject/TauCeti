/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Ideles.PicardGroup
public import TauCeti.RingTheory.IntegralOrder.Ideles.Toral

/-!
# Toral translates of an idele lattice

For an embedding `ι : E → B` and a finite idele `g` of an order `O` in `B`, let `Λ` be the
transported order in `E`. A finite idele `α` of `Λ` translates the lattice of `g` to the
lattice with local generators `ιᵥ(αᵥ) gᵥ`. We express this translate using right multiplication
by the conjugated idele `toralMap ι g hO α`.

The stabilizer is precisely the group of unit ideles of `Λ`. For commutative `E`, two
translates agree up to a global unit of `E` exactly when the corresponding ideal classes
of `Λ` agree. Together with `TauCeti.OrderIdeles.toPic_surjective` this describes the
classes of translates without assuming that the transported order is maximal.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019),
  §2.4.4, Remark 2.7 and Definition 2.8.
-/

public section
noncomputable section

open IsDedekindDomain TensorProduct Submodule
open scoped Pointwise

namespace TauCeti.OrderIdeles

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] [Algebra F B] [IsScalarTower A F B]
  {O : Subalgebra A B} {g : FiniteIdeles F O}

section ToralMap

variable {E : Type*} [Ring E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {ι : E →ₐ[A] B}

private theorem mem_units_toralMap_iff (hO : span F (O : Set B) = ⊤) (v : HeightOneSpectrum A)
    (x : (v.adicCompletionIntegers F ⊗[A] E)ˣ) :
    Units.map ((Algebra.TensorProduct.map (AlgHom.id (v.adicCompletionIntegers F) _) ι).toralMap
        (g v)).toMonoidHom x ∈ (O.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units ↔
      x ∈ ((toralOrder F O ι g).baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
  rw [baseChange_toralOrder hO v, Submonoid.mem_units_iff, Submonoid.mem_units_iff,
    ← map_inv, Units.coe_map, Units.coe_map]
  simp

/-- The conjugated map on finite ideles, with components `gᵥ⁻¹ ιᵥ(αᵥ) gᵥ`. -/
def toralMap (ι : E →ₐ[A] B) (g : FiniteIdeles F O) (hO : span F (O : Set B) = ⊤) :
    FiniteIdeles F (toralOrder F O ι g) →* FiniteIdeles F O :=
  RestrictedProduct.mapAlongMonoidHom _ _ (fun v ↦ v) Filter.tendsto_id
    (fun v : HeightOneSpectrum A ↦ Units.map ((Algebra.TensorProduct.map
      (AlgHom.id (v.adicCompletionIntegers F) _) ι).toralMap (g v)).toMonoidHom)
    (.of_forall fun v x ↦ (mem_units_toralMap_iff hO v x).mpr)

/-- The local component of the conjugated map. -/
@[simp]
theorem coe_toralMap_apply (hO : span F (O : Set B) = ⊤)
    (α : FiniteIdeles F (toralOrder F O ι g)) (v : HeightOneSpectrum A) :
    (toralMap ι g hO α v : v.adicCompletionIntegers F ⊗[A] B) =
      ↑(g v)⁻¹ * Algebra.TensorProduct.map (AlgHom.id (v.adicCompletionIntegers F)
        (v.adicCompletionIntegers F)) ι (α v) * ↑(g v) := by
  simp [toralMap]

/-- The conjugated map pulls the reference unit group back to the transported unit group. -/
@[simp]
theorem comap_unitIdeles_toralMap (hO : span F (O : Set B) = ⊤) :
    (unitIdeles F O).comap (toralMap ι g hO) = unitIdeles F (toralOrder F O ι g) := by
  ext α
  rw [Subgroup.mem_comap, mem_unitIdeles, mem_unitIdeles]
  exact forall_congr' fun v ↦ mem_units_toralMap_iff hO v (α v)

/-- Two translates coincide exactly up to the local units of the transported order. -/
theorem lattice_mul_toralMap_eq_iff (hO : span F (O : Set B) = ⊤)
    {α β : FiniteIdeles F (toralOrder F O ι g)} :
    lattice F O (g * toralMap ι g hO α) = lattice F O (g * toralMap ι g hO β) ↔
      α⁻¹ * β ∈ unitIdeles F (toralOrder F O ι g) := by
  rw [lattice_eq_lattice_iff hO, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    ← map_inv, ← map_mul, ← Subgroup.mem_comap, comap_unitIdeles_toralMap]

/-- Translating by a principal idele acts by the corresponding global element of `Bˣ`. -/
theorem mul_toralMap_principal (hO : span F (O : Set B) = ⊤) (b : Eˣ) :
    g * toralMap ι g hO (principal F _ (span_toralOrder hO) b) =
      principal F O hO (Units.map ι.toMonoidHom b) * g := by
  refine RestrictedProduct.ext _ _ fun v ↦ Units.ext ?_
  simp [← mul_assoc]

end ToralMap

/-- The classes of toral translates modulo the global action of `Eˣ` are distinguished
exactly by their Picard classes. -/
theorem toPic_eq_iff_exists_smul_lattice_eq {E : Type*} [CommRing E] [Algebra A E]
    [Algebra F E] [IsScalarTower A F E] {ι : E →ₐ[A] B} (hO : span F (O : Set B) = ⊤)
    {α β : FiniteIdeles F (toralOrder F O ι g)} :
    toPic (span_toralOrder hO) α = toPic (span_toralOrder hO) β ↔
      ∃ b : Eˣ, Units.map ι.toMonoidHom b • lattice F O (g * toralMap ι g hO β) =
        lattice F O (g * toralMap ι g hO α) := by
  rw [MonoidHom.eq_iff, ker_toPic, Subgroup.mem_sup_of_normal_right]
  have h (b : Eˣ) : Units.map ι.toMonoidHom b • lattice F O (g * toralMap ι g hO β) =
      lattice F O (g * toralMap ι g hO (principal F _ (span_toralOrder hO) b * β)) := by
    rw [← lattice_principal_mul hO, map_mul, ← mul_assoc, ← mul_assoc, mul_toralMap_principal]
  simp only [h, lattice_mul_toralMap_eq_iff hO, mul_inv_rev, mul_assoc]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, u, hu, he⟩
    refine ⟨b, ?_⟩
    rwa [mul_left_comm β⁻¹, ← he, inv_mul_cancel_left]
  · rintro ⟨b, hb⟩
    exact ⟨_, ⟨b, rfl⟩, _, hb, by rw [mul_left_comm _ β⁻¹, mul_inv_cancel_left]⟩

end TauCeti.OrderIdeles
