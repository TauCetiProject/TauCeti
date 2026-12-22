/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.RingTheory.Prismatic.Transversal

/-!
# The Breuil–Kisin twist of a transversal prism

Let `(A, I)` be a transversal prism and `I_r = I · φ(I) A ⋯ φ^(r - 1)(I) A`
(`TauCeti.Prismatic.BKTwist.Ir`). The map `I_(r + 1) / I_(r + 1) ^ 2 → I_r / I_r ^ 2` induced by
the inclusion is `p` times the divided transition map `c_r`
(`TauCeti.Prism.IsTransversal.cotangentTransition`), and following Bhatt and Lurie
(Construction 2.2.11) the **Breuil–Kisin twist** of `(A, I)` is the inverse limit
`A{1} = lim_r I_r / I_r ^ 2` along the maps `c_r`. It is the module from which the Breuil–Kisin
twists of arbitrary prisms are obtained by approximation with transversal prisms.

This file constructs `A{1}` as the limit of a tower of `A`-modules, with its projections
`π_r : A{1} → I_r / I_r ^ 2`. The undivided transition sends `π_(r + 1)(x)` to `p π_r(x)`, and
`π_r = c_r ∘ π_(r + 1)`. The projections are jointly injective, they are surjective because the
maps `c_r` are, and a family of linear maps into the `I_r / I_r ^ 2` compatible with the `c_r`
lifts uniquely to `A{1}`. Moreover `A{1}` has no `p`-torsion, `π_0 = 0`, and `I_r A{1}` lies in
the kernel of `π_r`.

If `I = ([p]_q)` for some `q` with `φ(q) = q ^ p`, as for the `q`-de Rham prism, then the classes
of the `q`-integers `[p ^ r]_q` in `I_r / I_r ^ 2 = ([p ^ r]_q) / ([p ^ r]_q) ^ 2` form a compatible
family, because `[p ^ (r + 1)]_q ≡ p [p ^ r]_q` modulo `I_r ^ 2`. They define an element of `A{1}`
(Bhatt and Lurie, Proposition 2.6.1).

## Main definitions

* `TauCeti.Prism.IsTransversal.twistTower`: the tower `I_r / I_r ^ 2` with transitions `c_r`.
* `TauCeti.Prism.IsTransversal.twist`: the Breuil–Kisin twist `A{1}`, its limit.
* `TauCeti.Prism.IsTransversal.twistProj`: the projections `π_r : A{1} → I_r / I_r ^ 2`.
* `TauCeti.Prism.IsTransversal.twistMk`, `TauCeti.Prism.IsTransversal.twistLift`: the element
  of `A{1}` given by a compatible family, and the linear map into `A{1}` given by a compatible
  family of linear maps.
* `TauCeti.Prism.IsTransversal.qIntegerTwist`: the element of `A{1}` given by the classes of the
  `[p ^ r]_q`, when `I = ([p]_q)` and `φ(q) = q ^ p`.

## Main results

* `TauCeti.Prism.IsTransversal.cotangentTransition_twistProj`: `c_r (π_(r + 1) x) = π_r x`.
* `TauCeti.Prism.IsTransversal.mapCotangent_twistProj`: the undivided transition sends
  `π_(r + 1)(x)` to `p π_r(x)`.
* `TauCeti.Prism.IsTransversal.twist_ext`: the projections detect equality.
* `TauCeti.Prism.IsTransversal.twistProj_surjective`: each `π_r` is surjective.
* `TauCeti.Prism.IsTransversal.isSMulRegular_twist`: `A{1}` has no `p`-torsion.
* `TauCeti.Prism.IsTransversal.twistProj_zero`: `π_0 = 0`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Construction 2.2.11,
  Proposition 2.2.12 and Proposition 2.6.1.
-/

public section

universe u

namespace TauCeti.Prism.IsTransversal

open CategoryTheory Opposite Ideal DeltaRing Prismatic.BKTwist

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B] {P : Prism p B}
  (hP : P.IsTransversal)

/-- The tower of conormal modules `I_r / I_r ^ 2` of a transversal prism `(B, I)`, whose transition
maps are the divided transition maps `c_r : I_(r + 1) / I_(r + 1) ^ 2 → I_r / I_r ^ 2`. -/
@[expose] noncomputable def twistTower : ModuleTower.{u} B :=
  Functor.ofOpSequence (X := fun r ↦ ModuleCat.of B (Ir (frobenius p B) P.ideal r).Cotangent)
    fun r ↦ ModuleCat.ofHom (hP.cotangentTransition r)

/-- The transition maps of the tower `I_r / I_r ^ 2` are the divided transition maps `c_r`. -/
@[simp]
theorem twistTower_transition (r : ℕ) :
    hP.twistTower.transition r = hP.cotangentTransition r := by
  simp only [twistTower, ModuleTower.transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  -- `ModuleCat.hom_ofHom`, stated for the carrier rather than `ModuleCat.of B _`
  rfl

/-- The **Breuil–Kisin twist** `A{1} = lim_r I_r / I_r ^ 2` of a transversal prism `(A, I)`, the
inverse limit along the divided transition maps `c_r` (Bhatt and Lurie, Construction 2.2.11). -/
abbrev twist : Type u :=
  hP.twistTower.lim

/-- The projection `π_r : A{1} → I_r / I_r ^ 2` from the Breuil–Kisin twist of a transversal
prism. -/
noncomputable def twistProj (r : ℕ) :
    hP.twist →ₗ[B] (Ir (frobenius p B) P.ideal r).Cotangent :=
  hP.twistTower.limπ r

theorem twistProj_def (r : ℕ) : hP.twistProj r = hP.twistTower.limπ r :=
  (rfl)

theorem twistProj_apply (r : ℕ) (x : hP.twist) :
    hP.twistProj r x = (x : hP.twistTower.Product) r :=
  hP.twistTower.limπ_apply r x

/-- The projections of the Breuil–Kisin twist are compatible with the divided transition maps:
`c_r (π_(r + 1) x) = π_r x`. -/
@[simp]
theorem cotangentTransition_twistProj (r : ℕ) (x : hP.twist) :
    hP.cotangentTransition r (hP.twistProj (r + 1) x) = hP.twistProj r x := by
  have h := hP.twistTower.transition_coe_lim_succ x r
  rw [twistTower_transition] at h
  rw [twistProj_apply, twistProj_apply]
  exact h

/-- `π_r = c_r ∘ π_(r + 1)`. -/
@[simp]
theorem cotangentTransition_comp_twistProj (r : ℕ) :
    hP.cotangentTransition r ∘ₗ hP.twistProj (r + 1) = hP.twistProj r :=
  LinearMap.ext (hP.cotangentTransition_twistProj r)

/-- The map `I_(r + 1) / I_(r + 1) ^ 2 → I_r / I_r ^ 2` induced by the inclusion sends
`π_(r + 1)(x)` to `p π_r(x)`. -/
theorem mapCotangent_twistProj (r : ℕ) (x : hP.twist) :
    mapCotangent (Ir (frobenius p B) P.ideal (r + 1)) (Ir (frobenius p B) P.ideal r)
        (AlgHom.id B B) (Ir_succ_le _ _ r) (hP.twistProj (r + 1) x) =
      (p : B) • hP.twistProj r x := by
  rw [← hP.natCast_smul_cotangentTransition, cotangentTransition_twistProj]

/-- Two elements of the Breuil–Kisin twist are equal when all their projections agree. -/
@[ext]
theorem twist_ext {x y : hP.twist} (h : ∀ r, hP.twistProj r x = hP.twistProj r y) : x = y :=
  ModuleTower.lim_ext _ h

/-- Each projection `π_r : A{1} → I_r / I_r ^ 2` is surjective. -/
theorem twistProj_surjective (r : ℕ) : Function.Surjective (hP.twistProj r) :=
  hP.twistTower.limπ_surjective
    (fun n ↦ by rw [twistTower_transition]; exact hP.cotangentTransition_surjective n) r

/-- The element of the Breuil–Kisin twist given by a family of elements `x_r ∈ I_r / I_r ^ 2`
compatible with the divided transition maps, `c_r (x_(r + 1)) = x_r`. -/
noncomputable def twistMk (x : ∀ r, (Ir (frobenius p B) P.ideal r).Cotangent)
    (hx : ∀ r, hP.cotangentTransition r (x (r + 1)) = x r) : hP.twist :=
  ⟨x, hP.twistTower.mem_lim.mpr fun r ↦ by rw [twistTower_transition]; exact hx r⟩

@[simp]
theorem twistProj_twistMk (x : ∀ r, (Ir (frobenius p B) P.ideal r).Cotangent)
    (hx : ∀ r, hP.cotangentTransition r (x (r + 1)) = x r) (r : ℕ) :
    hP.twistProj r (hP.twistMk x hx) = x r :=
  hP.twistProj_apply r _

/-- An element of the Breuil–Kisin twist is the element given by the family of its projections. -/
@[simp]
theorem twistMk_twistProj (x : hP.twist) :
    hP.twistMk (fun r ↦ hP.twistProj r x) (fun r ↦ hP.cotangentTransition_twistProj r x) = x :=
  hP.twist_ext fun r ↦ hP.twistProj_twistMk _ _ r

section Lift

variable {M : Type*} [AddCommGroup M] [Module B M]

/-- The universal property of the Breuil–Kisin twist: a family of linear maps
`f_r : M → I_r / I_r ^ 2` compatible with the divided transition maps lifts to `M → A{1}`. -/
noncomputable def twistLift (f : ∀ r, M →ₗ[B] (Ir (frobenius p B) P.ideal r).Cotangent)
    (hf : ∀ r, hP.cotangentTransition r ∘ₗ f (r + 1) = f r) : M →ₗ[B] hP.twist :=
  hP.twistTower.limLift f fun r ↦ by rw [twistTower_transition]; exact hf r

@[simp]
theorem twistProj_comp_twistLift (f : ∀ r, M →ₗ[B] (Ir (frobenius p B) P.ideal r).Cotangent)
    (hf : ∀ r, hP.cotangentTransition r ∘ₗ f (r + 1) = f r) (r : ℕ) :
    hP.twistProj r ∘ₗ hP.twistLift f hf = f r :=
  hP.twistTower.limπ_comp_limLift _ _ r

@[simp]
theorem twistProj_twistLift (f : ∀ r, M →ₗ[B] (Ir (frobenius p B) P.ideal r).Cotangent)
    (hf : ∀ r, hP.cotangentTransition r ∘ₗ f (r + 1) = f r) (r : ℕ) (m : M) :
    hP.twistProj r (hP.twistLift f hf m) = f r m :=
  LinearMap.congr_fun (hP.twistProj_comp_twistLift f hf r) m

/-- Two linear maps into the Breuil–Kisin twist are equal when their composites with all the
projections agree. -/
@[ext]
theorem twist_hom_ext {f g : M →ₗ[B] hP.twist}
    (h : ∀ r, hP.twistProj r ∘ₗ f = hP.twistProj r ∘ₗ g) : f = g :=
  ModuleTower.lim_hom_ext _ h

end Lift

/-- The Breuil–Kisin twist of a transversal prism has no `p`-torsion. -/
theorem isSMulRegular_twist : IsSMulRegular hP.twist (p : B) := fun x y hxy ↦
  hP.twist_ext fun r ↦ hP.isSMulRegular_cotangent_Ir r <| by
    simpa only [map_smul] using congrArg (hP.twistProj r) hxy

/-- The projection `π_0` to `I_0 / I_0 ^ 2 = 0` is zero. -/
@[simp]
theorem twistProj_zero : hP.twistProj 0 = 0 :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.zero_apply, ← one_smul B (hP.twistProj 0 x)]
    exact Cotangent.smul_eq_zero_of_mem (by rw [Ir_zero]; exact Submodule.mem_top) _

/-- `I_r A{1}` lies in the kernel of the projection `π_r : A{1} → I_r / I_r ^ 2`. -/
theorem Ir_smul_top_le_ker_twistProj (r : ℕ) :
    Ir (frobenius p B) P.ideal r • (⊤ : Submodule B hP.twist) ≤
      LinearMap.ker (hP.twistProj r) :=
  Submodule.smul_le.mpr fun a ha x _ ↦ by
    rw [LinearMap.mem_ker, map_smul, Cotangent.smul_eq_zero_of_mem ha]

section QInteger

open QCrys

variable {q : B} (hI : P.ideal = span {qInteger q p}) (hq : frobenius p B q = q ^ p)

/-- If `I = ([p]_q)` and `φ(q) = q ^ p`, the element of the Breuil–Kisin twist whose projection
to `I_r / I_r ^ 2` is the class of the `q`-integer `[p ^ r]_q`. These classes are compatible since
`[p ^ (r + 1)]_q ≡ p [p ^ r]_q` modulo `I_r ^ 2` (Bhatt and Lurie, Proposition 2.6.1). -/
noncomputable def qIntegerTwist : hP.twist :=
  hP.twistMk (fun r ↦ toCotangent _ ⟨qInteger q (p ^ r), hI ▸ qInteger_pow_mem_Ir hq r⟩)
    fun r ↦ by
      refine ((hP.eq_cotangentTransition_iff r).mpr ?_).symm
      rw [← map_smul]
      refine ((toCotangent_eq _).mpr ?_).trans (mapCotangent_toCotangent _ _ _ _ _).symm
      have h := qInteger_pow_succ_sub_mem_Ir_sq hq r
      rw [← hI] at h
      simpa using neg_mem h

/-- The projection of `TauCeti.Prism.IsTransversal.qIntegerTwist` to `I_r / I_r ^ 2` is the class of
`[p ^ r]_q`. -/
@[simp]
theorem twistProj_qIntegerTwist (r : ℕ) :
    hP.twistProj r (hP.qIntegerTwist hI hq) =
      toCotangent _ ⟨qInteger q (p ^ r), hI ▸ qInteger_pow_mem_Ir hq r⟩ :=
  hP.twistProj_twistMk _ _ r

end QInteger

end TauCeti.Prism.IsTransversal
