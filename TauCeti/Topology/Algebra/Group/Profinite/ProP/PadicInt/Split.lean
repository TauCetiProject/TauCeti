/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# Continuous surjections of abelian profinite groups onto `ℤ_p ^ X` split

Let `A` be a commutative profinite group and `X` a finite type. Every continuous surjective
homomorphism `f : A → ℤ_p ^ X` has a continuous homomorphic section
(`TauCeti.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`). Consequently every quotient
`A ⧸ T ≃ₜ* ℤ_p ^ X` splits: `A` is topologically isomorphic to `T × ℤ_p ^ X`, by an isomorphism
that is the inclusion on `T` and the quotient map on the second coordinate
(`TauCeti.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient`). Applied to the torsion subgroup
`T` of `A`, it chooses a complement `Γ ≅ ℤ_p ^ X` of the torsion. This is how an Iwasawa algebra
`O[[A]]` acquires a presentation `O[T]⟦X₁, …, X_r⟧` once `A ⧸ T` is known to be `ℤ_p ^ r`.

The group `A` need not be pro-`p`, so the `p`-adic powers of `A` are not available. They are
replaced by the powers `a ^ z` with exponents `z` in the profinite integers `ℤ̂`
(`TauCeti.zHat.lift`), restricted to the `p`-adic factor of `ℤ̂ = ∏_ℓ ℤ_ℓ`
(`TauCeti.zHat.ringEquivPiPadicInt`). If `f aₓ` is the coordinate vector `eₓ`, then
`f (aₓ ^ z) = z_p • eₓ` for the `p`-adic component `z_p` of `z`, so `t ↦ ∏ₓ aₓ ^ ι(tₓ)`, for the
inclusion `ι : ℤ_p → ℤ̂` of the `p`-adic factor, is the section.

## Main results

* `TauCeti.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`: a continuous surjection from a
  commutative profinite group onto `ℤ_p ^ X` has a continuous homomorphic section.
* `TauCeti.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient`: if `A ⧸ T ≃ₜ* ℤ_p ^ X`, then
  `A ≃ₜ* T × ℤ_p ^ X`, compatibly with the inclusion of `T` and the quotient map.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Sections 2.3 and 7.6.
-/

public section

open Additive Multiplicative

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] {X : Type*} [Finite X]

/-- **Continuous surjections onto `ℤ_p ^ X` split.** Let `A` be a commutative compact totally
disconnected group and `X` a finite type. Every continuous surjective homomorphism
`f : A → ℤ_p ^ X` has a continuous homomorphic section. -/
theorem exists_continuousMonoidHom_comp_eq_id_pi_padicInt (f : A →ₜ* Multiplicative (X → ℤ_[p]))
    (hf : Function.Surjective f) :
    ∃ s : Multiplicative (X → ℤ_[p]) →ₜ* A, f.comp s = ContinuousMonoidHom.id _ := by
  classical
  have := Fintype.ofFinite X
  -- The inclusion `φ : ℤ_p → ℤ̂` of the `p`-adic factor, a section of the `p`-adic component.
  let φ : ℤ_[p] →+ Additive zHat.{0} := zHat.ringEquivPiPadicInt.symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun ℓ : Nat.Primes ↦ ℤ_[ℓ]) ⟨p, hp.out⟩)
  have hφ_cont : Continuous φ :=
    zHat.continuous_ringEquivPiPadicInt_symm.comp
      (continuous_single (A := fun ℓ : Nat.Primes ↦ ℤ_[ℓ]) ⟨p, hp.out⟩)
  have hφ (t : ℤ_[p]) : zHat.component p (φ t) = t :=
    (zHat.component_ringEquivPiPadicInt_symm _ ⟨p, hp.out⟩).trans (Pi.single_eq_same _ _)
  let ι (t : ℤ_[p]) : zHat.{0} := toMul (φ t)
  have hι_add (t t' : ℤ_[p]) : ι (t + t') = ι t * ι t' := by
    simp only [ι, map_add, toMul_add]
  have hι_zero : ι 0 = 1 := by simp only [ι, map_zero, toMul_zero]
  have hι_cont : Continuous ι := continuous_toMul.comp hφ_cont
  have hι (t : ℤ_[p]) : zHat.component p (ofMul (ι t)) = t := by
    rw [ofMul_toMul, hφ]
  -- Lifts `a x` of the coordinate vectors, and the values of `f` on the powers `a x ^ z`, `z ∈ ℤ̂`.
  choose a ha using fun x : X ↦ hf (ofAdd (Pi.single x 1))
  have hlift (x : X) (z : zHat.{0}) :
      f (zHat.lift (a x) z) = ofAdd (zHat.component p (ofMul z) • Pi.single x 1) := by
    let g : Multiplicative ℤ_[p] →ₜ* Multiplicative (X → ℤ_[p]) :=
      ⟨AddMonoidHom.toMultiplicative
          (LinearMap.toSpanSingleton ℤ_[p] (X → ℤ_[p]) (Pi.single x 1)).toAddMonoidHom,
        continuous_ofAdd.comp ((continuous_toAdd).smul continuous_const)⟩
    have hg (t : Multiplicative ℤ_[p]) : g t = ofAdd (t.toAdd • Pi.single x 1) := rfl
    have h1 : ofAdd (Pi.single x 1) = g (ofAdd 1) := by rw [hg, toAdd_ofAdd, one_smul]
    rw [zHat.map_lift, ha, h1, ← zHat.map_lift, zHat.lift_ofAdd_one_padicInt_apply, hg,
      toAdd_ofAdd]
  -- The section `t ↦ ∏ₓ (a x) ^ ι(tₓ)`.
  let s : Multiplicative (X → ℤ_[p]) →ₜ* A :=
    { toFun t := ∏ x, zHat.lift (a x) (ι (t.toAdd x))
      map_one' := by simp [hι_zero]
      map_mul' t t' := by
        simp only [toAdd_mul, Pi.add_apply, hι_add, map_mul, Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun x _ ↦ (zHat.lift (a x)).continuous.comp
        (hι_cont.comp ((continuous_apply x).comp continuous_toAdd)) }
  have hs_apply (t) : s t = ∏ x, zHat.lift (a x) (ι (t.toAdd x)) := rfl
  refine ⟨s, continuousMonoidHom_ext_multiplicative_pi_padicInt p X fun x ↦ ?_⟩
  have hs : s (ofAdd (Pi.single x 1)) = zHat.lift (a x) (ι 1) := by
    rw [hs_apply, toAdd_ofAdd,
      Finset.prod_eq_single x (fun y _ hyx ↦ by simp [Pi.single_eq_of_ne hyx, hι_zero])
      (by simp), Pi.single_eq_same]
  simp [hs, hlift, hι]

/-- **A quotient `A ⧸ T ≅ ℤ_p ^ X` splits off.** Let `A` be a commutative compact totally
disconnected group, and `T` a subgroup with
`e : A ⧸ T ≃ₜ* ℤ_p ^ X` for a finite type `X`. Then `A` is topologically isomorphic to
`T × ℤ_p ^ X`, by an isomorphism that is the inclusion on `T` and `e` composed with the quotient
map on the second coordinate. -/
theorem exists_continuousMulEquiv_prod_pi_padicInt_of_quotient {T : Subgroup A}
    (e : A ⧸ T ≃ₜ* Multiplicative (X → ℤ_[p])) :
    ∃ g : A ≃ₜ* T × Multiplicative (X → ℤ_[p]),
      (∀ t : T, g t = (t, 1)) ∧ ∀ a, (g a).2 = e a := by
  let f : A →ₜ* Multiplicative (X → ℤ_[p]) :=
    e.toContinuousMonoidHom.comp ⟨QuotientGroup.mk' T, QuotientGroup.continuous_mk⟩
  have hf (a : A) : f a = e a := rfl
  have hfT (a : A) : f a = 1 ↔ a ∈ T := by
    rw [hf, map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  obtain ⟨s, hs⟩ := exists_continuousMonoidHom_comp_eq_id_pi_padicInt f
    (e.surjective.comp (QuotientGroup.mk'_surjective T))
  have hfs (t : Multiplicative (X → ℤ_[p])) : f (s t) = t := DFunLike.congr_fun hs t
  have hmem (a : A) : a * (s (f a))⁻¹ ∈ T := by
    rw [← hfT, map_mul, map_inv, hfs, mul_inv_cancel]
  refine ⟨{ toFun a := (⟨a * (s (f a))⁻¹, hmem a⟩, f a)
            invFun y := y.1 * s y.2
            left_inv a := by simp
            right_inv y := by
              have hy : f y.1 = 1 := (hfT y.1).mpr y.1.property
              ext <;> simp [hy, hfs]
            map_mul' a b := by
              ext <;> simp [mul_mul_mul_comm, mul_comm]
            continuous_toFun := by
              refine Continuous.prodMk (Continuous.subtype_mk ?_ _) f.continuous
              exact continuous_id.mul (s.continuous.comp f.continuous).inv
            continuous_invFun := continuous_subtypeVal.comp continuous_fst |>.mul
              (s.continuous.comp continuous_snd) }, fun t ↦ ?_, fun a ↦ hf a⟩
  have ht : f t = 1 := (hfT t).mpr t.property
  ext <;> simp [ht]

end TauCeti
