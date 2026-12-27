/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
import TauCeti.Algebra.Module.Rat

/-!
# Torsion and Tate modules of a uniformised group

Let `A` be a commutative group scheme over `Spec k` whose group `A(R)` of `R`-points has a
uniformisation `e : V → A(R)` (`TauCeti.SchemePointTopology.IsUniformization`), with kernel the
lattice `Λ`. The exact sequence `0 → Λ → V → A(R) → 0` computes the torsion of `A(R)`:

* for `m ≠ 0`, the points killed by `m` are `Λ / mΛ`, the class of `l ∈ Λ` corresponding to the
  point `e (l / m)`;
* for a prime `p`, the `p`-adic Tate module of `A(R)` is `ℤ_[p] ⊗ Λ`, as a `ℤ_[p]`-module, the
  element `1 ⊗ l` corresponding to the compatible family of the points `e (l / pⁿ)`.

Multiplication by `m` from the points killed by `m * n` to those killed by `n` is the reduction
`Λ / mnΛ → Λ / nΛ`. All identifications are natural: a homomorphism `g : A ⟶ B` of uniformised
group schemes acts on them through the map of lattices
`TauCeti.SchemePointTopology.IsUniformization.latticeMap`. For the identity of `A` and two
uniformisations of `A(R)`, this says that the identifications do not depend on the uniformisation.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.torsionEquiv`: the isomorphism `A(R)[m] ≃ Λ / mΛ`.
* `TauCeti.SchemePointTopology.IsUniformization.tateModuleEquiv`: the isomorphism
  `T_p A(R) ≃ ℤ_[p] ⊗ Λ`.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.coe_torsionEquiv_symm_mk`,
  `TauCeti.SchemePointTopology.IsUniformization.proj_tateModuleEquiv_symm_one_tmul`: the two
  isomorphisms on elements.
* `TauCeti.SchemePointTopology.IsUniformization.torsionEquiv_eq_factor`: multiplication on torsion
  corresponds to reduction of lattice classes.
* `TauCeti.SchemePointTopology.IsUniformization.torsionEquiv_torsionByMap`,
  `TauCeti.SchemePointTopology.IsUniformization.tateModuleEquiv_mapLinearMap`: naturality.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), § 1.2, p. 3,
  <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj Function

open scoped TensorProduct Pointwise

namespace TauCeti.SchemePointTopology.IsUniformization

/-- The sequence `ker e → V → G` of a homomorphism `e : V → G` is exact. -/
private theorem exact_subtype_ker {V G : Type*} [AddCommGroup V] [AddCommGroup G] (e : V →+ G) :
    Exact e.ker.toIntSubmodule.subtype e.toIntLinearMap := fun v ↦
  ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.property⟩

/-- In `V`, every vector is `m` times its quotient by `m`, for a nonzero integer `m`. -/
private theorem eq_zsmul_inv_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℤ} (hm : m ≠ 0)
    (v : V) : v = m • (m : ℂ)⁻¹ • v := by
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_inv_smul₀ (Int.cast_ne_zero.2 hm)]

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]

section Torsion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [IsCommMonObj A]
  {e : V →+ Additive (Points (R := R) A.hom)}

/-- **The torsion of a uniformised group.** For a uniformisation `e : V → A(R)` with kernel `Λ` and
a nonzero integer `m`, the points of `A(R)` killed by `m` are `Λ / mΛ`: the class of `l` corresponds
to `e (l / m)`. -/
noncomputable def torsionEquiv (h : IsUniformization e) {m : ℤ} (hm : m ≠ 0) :
    Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m ≃ₗ[ℤ]
      QuotSMulTop m e.ker.toIntSubmodule :=
  torsionByδEquiv m (exact_subtype_ker e) (Submodule.injective_subtype _) h.surjective
    (bijective_zsmul_of_ne_zero ℂ hm)

/-- The torsion isomorphism is the connecting map of `0 → Λ → V → A(R) → 0`. -/
private theorem torsionEquiv_eq_torsionByδ (h : IsUniformization e) {m : ℤ} (hm : m ≠ 0)
    (x : Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m) :
    h.torsionEquiv hm x =
      torsionByδ m (exact_subtype_ker e) (Submodule.injective_subtype _) h.surjective x :=
  torsionByδEquiv_apply _ _ _ _ x

/-- A point `x = e v` killed by `m` corresponds to the class of `m • v ∈ Λ`. -/
theorem torsionEquiv_eq_mk (h : IsUniformization e) {m : ℤ} (hm : m ≠ 0)
    (x : Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m) {v : V} (hv : e v = x)
    {l : e.ker.toIntSubmodule} (hl : (l : V) = m • v) :
    h.torsionEquiv hm x = Submodule.Quotient.mk l :=
  (h.torsionEquiv_eq_torsionByδ hm x).trans (torsionByδ_eq _ _ _ x hv hl)

/-- **The point of a class in `Λ / mΛ`**: the class of `l ∈ Λ` corresponds to the point
`e (l / m)`. -/
@[simp]
theorem coe_torsionEquiv_symm_mk (h : IsUniformization e) {m : ℤ} (hm : m ≠ 0)
    (l : e.ker.toIntSubmodule) :
    ((h.torsionEquiv hm).symm (Submodule.Quotient.mk l) : Additive (Points (R := R) A.hom)) =
      e ((m : ℂ)⁻¹ • (l : V)) := by
  have hmem : e ((m : ℂ)⁻¹ • (l : V)) ∈
      Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m := by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, ← eq_zsmul_inv_smul hm]
    exact l.property
  exact congrArg Subtype.val ((h.torsionEquiv hm).symm_apply_eq.2
    (h.torsionEquiv_eq_mk hm ⟨_, hmem⟩ rfl (eq_zsmul_inv_smul hm _)).symm)

/-- **Multiplication on torsion is reduction of lattice classes.** If `x` is killed by `m * n` and
`y = m • x`, which is killed by `n`, the class of `y` in `Λ / nΛ` is the reduction of the class of
`x` in `Λ / mnΛ`. -/
theorem torsionEquiv_eq_factor (h : IsUniformization e) {m n : ℤ} (hmn : m * n ≠ 0)
    (x : Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) (m * n))
    (y : Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) n)
    (hy : (y : Additive (Points (R := R) A.hom)) = m • (x : Additive (Points (R := R) A.hom))) :
    h.torsionEquiv (right_ne_zero_of_mul hmn) y =
      Submodule.factor (by rw [mul_smul]; exact Submodule.smul_le_self_of_tower m _)
        (h.torsionEquiv hmn x) := by
  rw [torsionEquiv_eq_torsionByδ, torsionEquiv_eq_torsionByδ]
  exact torsionByδ_apply_eq_factor_of_eq_smul (exact_subtype_ker e) (Submodule.injective_subtype _)
    h.surjective x y hy

variable [IsCommMonObj B] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {e' : V' →+ Additive (Points (R := R) B.hom)}

/-- **Naturality of the torsion isomorphism.** A homomorphism `g : A ⟶ B` of uniformised group
schemes acts on `A(R)[m] ≃ Λ / mΛ` through its map of lattices. -/
theorem torsionEquiv_torsionByMap (h : IsUniformization e) (h' : IsUniformization e') (g : A ⟶ B)
    [IsMonHom g] {m : ℤ} (hm : m ≠ 0)
    (x : Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m) :
    h'.torsionEquiv hm
        (torsionByMap m (mapMonoidHom (R := R) g).toAdditive.toIntLinearMap x) =
      QuotSMulTop.map m (h.latticeMap h' g) (h.torsionEquiv hm x) := by
  rw [torsionEquiv_eq_torsionByδ, torsionEquiv_eq_torsionByδ]
  exact LinearMap.congr_fun (torsionByδ_comp_torsionByMap (r := m) (exact_subtype_ker e)
    (Submodule.injective_subtype _) h.surjective (exact_subtype_ker e')
    (Submodule.injective_subtype _) h'.surjective (α := h.latticeMap h' g)
    (β := (h.linearLift h' g).restrictScalars ℤ)
    (γ := (mapMonoidHom (R := R) g).toAdditive.toIntLinearMap)
    (LinearMap.ext fun l ↦ (h.coe_latticeMap_apply h' g l).symm)
    (LinearMap.ext fun v ↦ by simp)) x

end Torsion

section TateModule

/- The spaces `V` and `V'` are in `Type`, because `PadicInt.tensorAdicCompletionEquiv`, on which
`tateModuleδPadicEquiv` rests, is stated for groups in `Type`. -/
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [IsCommMonObj A] {e : V →+ Additive (Points (R := R) A.hom)} (p : ℕ) [Fact p.Prime]

/-- **The Tate module of a uniformised group.** For a uniformisation `e : V → A(R)` by a
finite-dimensional space, with kernel `Λ`, and a prime `p`, the `p`-adic Tate module of `A(R)` is
`ℤ_[p] ⊗ Λ`: the element `1 ⊗ l` corresponds to the compatible family of the points
`e (l / pⁿ)`. -/
noncomputable def tateModuleEquiv (h : IsUniformization e) :
    TateModule p (Additive (Points (R := R) A.hom)) ≃ₗ[ℤ_[p]]
      ℤ_[p] ⊗[ℤ] e.ker.toIntSubmodule :=
  have := h.finite_toIntSubmodule_ker
  tateModuleδPadicEquiv p (exact_subtype_ker e) (Submodule.injective_subtype _) h.surjective
    (bijective_zsmul_of_ne_zero ℂ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- **The Tate-module point of a lattice vector**: the `n`-th level of the point corresponding to
`1 ⊗ l` is `e (l / pⁿ)`. -/
@[simp]
theorem proj_tateModuleEquiv_symm_one_tmul (h : IsUniformization e) (l : e.ker.toIntSubmodule)
    (n : ℕ) :
    (TateModule.proj n ((h.tateModuleEquiv p).symm (1 ⊗ₜ l)) :
      Additive (Points (R := R) A.hom)) = e (((p : ℂ) ^ n)⁻¹ • (l : V)) := by
  have := h.finite_toIntSubmodule_ker
  refine proj_tateModuleδPadicEquiv_symm_one_tmul p _ _ _ _ l ?_
  have hpn : ((p ^ n : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  simpa using eq_zsmul_inv_smul hpn (l : V)

variable [IsCommMonObj B] {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] {e' : V' →+ Additive (Points (R := R) B.hom)}

/-- **Naturality of the Tate-module isomorphism.** A homomorphism `g : A ⟶ B` of uniformised group
schemes acts on `T_p A(R) ≃ ℤ_[p] ⊗ Λ` through the base change of its map of lattices. -/
theorem tateModuleEquiv_mapLinearMap (h : IsUniformization e) (h' : IsUniformization e')
    (g : A ⟶ B) [IsMonHom g] (x : TateModule p (Additive (Points (R := R) A.hom))) :
    h'.tateModuleEquiv p (TateModule.mapLinearMap (mapMonoidHom (R := R) g).toAdditive x) =
      (h.latticeMap h' g).baseChange ℤ_[p] (h.tateModuleEquiv p x) :=
  have := h.finite_toIntSubmodule_ker
  have := h'.finite_toIntSubmodule_ker
  tateModuleδPadicEquiv_mapLinearMap p (exact_subtype_ker e) (Submodule.injective_subtype _)
    h.surjective (exact_subtype_ker e') (Submodule.injective_subtype _) h'.surjective _ _
    (β := (h.linearLift h' g).restrictScalars ℤ)
    (fun l ↦ (h.coe_latticeMap_apply h' g l).symm) (fun v ↦ by simp) x

end TateModule

end TauCeti.SchemePointTopology.IsUniformization
