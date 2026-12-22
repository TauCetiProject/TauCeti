/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.RepresentationTheory.Coinduced

/-!
# Tate cohomology of modules induced and coinduced from the trivial subgroup

For a finite group `G`, every Tate cohomology group of the representation `Coind_⊥^G X` coinduced
from the trivial subgroup vanishes (Milne, *Class Field Theory*, II 3.1): in positive degrees this
is Shapiro's lemma for cohomology, in degrees below `-1` Shapiro's lemma for homology (induction and
coinduction from the trivial subgroup agree for a finite group), and degrees `0` and `-1` are
checked by hand. The same holds for `Ind_⊥^G X`. For a finite subgroup `S` of an arbitrary
group `G`, the Tate cohomology of `S` with coefficients in the restrictions of `Coind_⊥^G X`,
`Ind_⊥^G X` and `k[G]` vanishes as well. These statements follow
`ClassFieldTheory/Cohomology/IndCoind/TrivialCohomology.lean` in `kbuzzard/ClassFieldTheory`,
commit `ccc3323c6750abca25b49b35106f54eb3a398509`.

More generally, Tate cohomology vanishes for every representation whose identity is a norm
`x ↦ ∑ g, g φ(g⁻¹ x)` of a linear map `φ`, since such an identity factors through
`Coind_⊥^G`. This criterion is stable under reduction modulo a scalar `r : k`. Hence a
representation free of rank one over `k[G]` remains Tate-trivial modulo `r`, read as an integral
representation. This is the form in which the graded pieces `A ⧸ ϖ • A` of a Galois-stable lattice
`A` in a local field enter Serre's computation of the Herbrand quotient of its local units
(Serre, *Local class field theory*, VI §1.4).

## Main statements

* `TauCeti.TateCohomology.isZero_coindBot`, `TauCeti.TateCohomology.isZero_indBot`: for a finite
  group `G`, `Ĥⁿ(G, Coind_⊥^G X) = 0` and `Ĥⁿ(G, Ind_⊥^G X) = 0` for all `n : ℤ` (Milne II 3.1).
* `TauCeti.TateCohomology.isZero_leftRegular`: for a finite group `G`, `Ĥⁿ(G, k[G]) = 0`.
* `TauCeti.TateCohomology.isZero_res_coindBot`, `TauCeti.TateCohomology.isZero_res_indBot`,
  `TauCeti.TateCohomology.isZero_res_leftRegular`: for a finite subgroup `S` of any group `G`,
  `Ĥⁿ(S, Coind_⊥^G X) = Ĥⁿ(S, Ind_⊥^G X) = Ĥⁿ(S, k[G]) = 0` for all `n : ℤ`.
* `TauCeti.TateCohomology.isZero_of_forall_eq_sum`: if the identity of `C` is a norm
  `x ↦ ∑ g, g φ(g⁻¹ x)`, then `Ĥⁿ(G, C) = 0` for all `n : ℤ`.
* `TauCeti.TateCohomology.isZero_ihom_coindBot`, `TauCeti.TateCohomology.isZero_ihom_indBot`:
  `Ĥⁿ(G, Homₖ(Coind_⊥^G X, N)) = Ĥⁿ(G, Homₖ(Ind_⊥^G X, N)) = 0` for every representation `N`.
* `TauCeti.TateCohomology.isZero_restrictScalars_of_equiv_leftRegular`: if `V` is free of rank
  one over `k[G]`, then `Ĥⁿ(G, V) = 0` over `ℤ`.
* `TauCeti.TateCohomology.isZero_restrictScalars_quotSMulTop_of_equiv_leftRegular`: if `V` is
  free of rank one over `k[G]`, then `Ĥⁿ(G, V ⧸ r • V) = 0` over `ℤ` for every `r : k`.

## References

* J. S. Milne, *Class Field Theory*, Chapter II, §3.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §1.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Fintype

variable [Fintype G] (X : Type u) [AddCommGroup X] [Module k X]

/-- Degree-zero Tate cohomology of a representation coinduced from the trivial subgroup vanishes
(Milne II 3.1, case `r = 0`). -/
theorem isZero_coindBot_zero : IsZero (tateCohomology (coindBot k G X) 0) := by
  classical
  have : Subsingleton (tateCohomology (coindBot k G X) 0) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x using H0_induction_on with
    | h y =>
      rw [H0π_eq_zero_iff, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.mem_range]
      -- An invariant function is constant, with value `c := y 1`.
      have hconst : ∀ h : G, (y.val).val h = (y.val).val 1 := fun h ↦ by
        have h1 := Representation.coe_coind_apply _ _ h 1 y.val
        rw [y.property h, one_mul] at h1
        exact h1.symm
      -- The function supported at `1` with value `c` has norm the constant function `c`.
      refine ⟨(coindBotEquivPi k G X).symm fun h ↦ if h = 1 then (y.val).val 1 else 0, ?_⟩
      refine Subtype.ext (funext fun h ↦ ?_)
      have hval : ∀ g : G, (((coindBot k G X).ρ g)
          ((coindBotEquivPi k G X).symm fun h ↦ if h = 1 then (y.val).val 1 else 0)).val h =
            if h * g = 1 then (y.val).val 1 else 0 := fun g ↦ by
        rw [Representation.coe_coind_apply, coindBotEquivPi_symm_apply_coe]
      rw [hconst h]
      simp only [Representation.norm, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
        hval]
      rw [Finset.sum_eq_single h⁻¹
        (fun g _ hg ↦ ite_eq_right fun H ↦ hg (mul_eq_one_iff_inv_eq.1 H).symm)
        (fun H ↦ (H (Finset.mem_univ _)).elim)]
      simp
  exact ModuleCat.isZero_of_subsingleton _

/-- Degree `-1` Tate cohomology of a representation coinduced from the trivial subgroup vanishes
(Milne II 3.1, case `r = -1`). -/
theorem isZero_coindBot_negOne : IsZero (tateCohomology (coindBot k G X) (-1)) := by
  classical
  have : Subsingleton (tateCohomology (coindBot k G X) (-1)) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x using HNegOne_induction_on with
    | h y =>
      rw [HNegOneπ_eq_zero_iff, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply]
      -- The point function at `1` with value `x`; `ρ g⁻¹` moves it to the point function at `g`.
      set δ : X → coindBot k G X :=
        fun x ↦ (coindBotEquivPi k G X).symm fun h ↦ if h = 1 then x else 0 with hδ
      clear_value δ
      have hδval : ∀ (h : G) (x : X), (δ x).val h = if h = 1 then x else 0 := fun h x ↦ by
        rw [hδ, coindBotEquivPi_symm_apply_coe]
      have hδ_apply : ∀ (g h : G) (x : X), (((coindBot k G X).ρ g) (δ x)).val h =
          if h * g = 1 then x else 0 := fun g h x ↦ by
        rw [Representation.coe_coind_apply, hδval]
      -- The norm of `y` vanishes, so the values of `y` sum to zero.
      have hsum : ∑ g : G, (y.val).val g = 0 := by
        have hval : ∀ c : G, (((coindBot k G X).ρ c) y.val).val 1 = (y.val).val c := fun c ↦ by
          rw [Representation.coe_coind_apply, one_mul]
        have h0 := congrArg (fun f : coindBot k G X ↦ f.val 1) y.property
        simp only [Representation.norm, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
          hval, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
        exact h0
      -- `y` is the sum over `g` of `ρ g⁻¹ (δ (y g)) - δ (y g)`, each a generator of the
      -- augmentation submodule.
      have hdecomp : y.val =
          ∑ g : G, (((coindBot k G X).ρ g⁻¹) (δ ((y.val).val g)) - δ ((y.val).val g)) := by
        refine Subtype.ext (funext fun h ↦ ?_)
        simp only [Submodule.coe_sum, Submodule.coe_sub, Finset.sum_apply, Pi.sub_apply,
          hδ_apply, hδval, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single h (fun g _ hg ↦ ite_eq_right fun H ↦ hg (by
          simpa [eq_comm] using mul_inv_eq_one.1 H)) (fun H ↦ (H (Finset.mem_univ _)).elim)]
        by_cases hh : h = 1
        · subst hh
          simp [hsum]
        · simp [hh]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun g _ ↦ Representation.Coinvariants.sub_mem_ker _ _
  exact ModuleCat.isZero_of_subsingleton _

/-- For a finite group, all Tate cohomology of a representation coinduced from the trivial
subgroup vanishes (Milne II 3.1). -/
theorem isZero_coindBot (n : ℤ) : IsZero (tateCohomology (coindBot k G X) n) :=
  match n with
  | .ofNat (n + 1) =>
    (groupCohomology.isZero_coindBot_succ X n).of_iso
      ((_root_.TateCohomology.isoGroupCohomology (n + 1)).app (coindBot k G X))
  | 0 => isZero_coindBot_zero X
  | .negSucc 0 => isZero_coindBot_negOne X
  | .negSucc (n + 1) =>
    ((groupHomology.isZero_indBot_succ X n).of_iso
      ((groupHomology.functor k G (n + 1)).mapIso (indBotIsoCoindBot X).symm)).of_iso
      ((_root_.TateCohomology.isoGroupHomology (Int.negSucc (n + 1)) (n + 1) rfl).app
        (coindBot k G X))

/-- For a finite group, all Tate cohomology of a representation induced from the trivial
subgroup vanishes (Milne II 3.1). -/
theorem isZero_indBot (n : ℤ) : IsZero (tateCohomology (indBot k G X) n) :=
  (isZero_coindBot X n).of_iso ((tateCohomologyFunctor n).mapIso (indBotIsoCoindBot X))

omit X in
/-- For a finite group, all Tate cohomology of the left regular representation `k[G]` vanishes. -/
theorem isZero_leftRegular (n : ℤ) : IsZero (tateCohomology (leftRegular k G) n) :=
  (isZero_indBot k n).of_iso ((tateCohomologyFunctor n).mapIso indBotIsoLeftRegular.symm)

omit X in
/-- For a finite group, a morphism of representations which is the norm
`x ↦ ∑ g, B.ρ g (φ (A.ρ g⁻¹ x))` of a linear map `φ : A → B` induces zero on Tate cohomology in
every degree: it factors through the coinduced representation `Coind_⊥^G A`, whose Tate cohomology
vanishes. -/
theorem map_eq_zero_of_hom_apply_eq_sum {A B : Rep k G} (f : A ⟶ B) (φ : A.V →ₗ[k] B.V)
    (hf : ∀ x, f.hom x = ∑ g : G, B.ρ g (φ (A.ρ g⁻¹ x))) (n : ℤ) :
    (tateCohomologyFunctor n).map f = 0 := by
  -- `f` is the embedding `x ↦ (h ↦ A.ρ h x)` into `Coind_⊥^G A` followed by
  -- `u ↦ ∑ h, B.ρ h⁻¹ (φ (u h))`, which is equivariant because `G` acts on `u` by right
  -- translation.
  let ψ₀ : coindBot k G A.V →ₗ[k] B.V :=
    ∑ h : G, B.ρ h⁻¹ ∘ₗ φ ∘ₗ LinearMap.proj h ∘ₗ (coindBotEquivPi k G A.V).toLinearMap
  let ψ : coindBot k G A.V ⟶ B := Rep.ofHom <|
    ψ₀.intertwiningMap_of_isIntertwiningMap (ρ := (coindBot k G A.V).ρ) (σ := B.ρ) fun g u ↦ by
      simp only [ψ₀, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, coindBotEquivPi_apply, LinearMap.proj_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
      simp only [Equiv.coe_mulRight, ← _root_.mul_apply_eq_comp, ← map_mul, mul_inv_rev,
        mul_inv_cancel_left]
      rw [Representation.coe_coind_apply]
  have hfac : f = coindBotUnit A ≫ ψ := by
    ext x
    simp only [Representation.IntertwiningMap.coe_toLinearMap, Rep.comp_apply, hf, ψ, ψ₀,
      ConcreteCategory.hom_ofHom, LinearMap.toIntertwiningMap, LinearMap.coe_sum,
      LinearMap.coe_comp, LinearMap.coe_proj, LinearEquiv.coe_toLinearMap, Finset.sum_apply,
      Function.comp_apply, Function.eval, coindBotEquivPi_apply, coindBotUnit_hom_apply_coe]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp
  rw [hfac, CategoryTheory.Functor.map_comp, (isZero_coindBot A.V n).eq_zero_of_src
    ((tateCohomologyFunctor n).map ψ), Limits.comp_zero]

omit X in
/-- If the identity of `C` is the norm `x ↦ ∑ g, C.ρ g (φ (C.ρ g⁻¹ x))` of a `k`-linear map `φ`,
then all Tate cohomology of `C` vanishes: the identity of `C` factors through the coinduced
representation `Coind_⊥^G C`. -/
theorem isZero_of_forall_eq_sum {C : Rep k G} (φ : C.V →ₗ[k] C.V)
    (hφ : ∀ x, x = ∑ g : G, C.ρ g (φ (C.ρ g⁻¹ x))) (n : ℤ) : IsZero (tateCohomology C n) := by
  rw [IsZero.iff_id_eq_zero, ← (tateCohomologyFunctor n).map_id]
  exact map_eq_zero_of_hom_apply_eq_sum (𝟙 C) φ hφ n

omit X in
/-- If the identity of `C` is the norm `x ↦ ∑ g, C.ρ g (φ (C.ρ g⁻¹ x))` of a `k`-linear map `φ`,
then for every representation `M` all Tate cohomology of `M ⊗ C` vanishes: the identity of `M ⊗ C`
is the norm of `M ⊗ φ`. -/
theorem isZero_tensor_of_forall_eq_sum {C : Rep k G} (φ : C.V →ₗ[k] C.V)
    (hφ : ∀ x, x = ∑ g : G, C.ρ g (φ (C.ρ g⁻¹ x))) (M : Rep k G) (n : ℤ) :
    IsZero (tateCohomology (M ⊗ C) n) := by
  refine isZero_of_forall_eq_sum (LinearMap.lTensor M.V φ) (fun x ↦ ?_) n
  induction x using TensorProduct.inductionOn with
  | tmul m c =>
    conv_lhs => rw [hφ c]
    simp [TensorProduct.tmul_sum, Representation.tprod_apply,
      ← _root_.mul_apply_eq_comp, ← map_mul, -FunLike.coe_mul_eq_comp]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, Finset.sum_add_distrib]

omit X in
/-- If the identity of `C` is the norm `x ↦ ∑ g, C.ρ g (φ (C.ρ g⁻¹ x))` of a `k`-linear map `φ`,
then for every representation `N` all Tate cohomology of `Homₖ(C, N)` vanishes: the identity of
`Homₖ(C, N)` is the norm of precomposition with `φ`. -/
theorem isZero_ihom_of_forall_eq_sum {C : Rep k G} (φ : C.V →ₗ[k] C.V)
    (hφ : ∀ x, x = ∑ g : G, C.ρ g (φ (C.ρ g⁻¹ x))) (N : Rep k G) (n : ℤ) :
    IsZero (tateCohomology ((ihom C).obj N) n) := by
  refine isZero_of_forall_eq_sum (C := (ihom C).obj N) (LinearMap.lcomp k N.V φ)
    (fun (ℓ : C.V →ₗ[k] N.V) ↦ ?_) n
  have h : ℓ = ∑ g : G, N.ρ g ∘ₗ ((N.ρ g⁻¹ ∘ₗ ℓ ∘ₗ C.ρ g⁻¹⁻¹) ∘ₗ φ) ∘ₗ C.ρ g⁻¹ :=
    LinearMap.ext fun x ↦ by
      conv_lhs => rw [hφ x]
      simp [LinearMap.sum_apply]
  -- The action on `Homₖ(C, N)` is `ℓ ↦ N.ρ g ∘ ℓ ∘ C.ρ g⁻¹` by definition of the internal hom.
  exact h

/-- For a finite group, the identity of `Coind_⊥^G X` is the norm of a `k`-linear map, namely of the
projection onto the functions supported at `1`. -/
theorem exists_forall_eq_sum_coindBot :
    ∃ φ : (coindBot k G X).V →ₗ[k] (coindBot k G X).V,
      ∀ x, x = ∑ g : G, (coindBot k G X).ρ g (φ ((coindBot k G X).ρ g⁻¹ x)) := by
  classical
  -- `φ` sends a function to the function supported at `1` with the same value there.
  set φ : (coindBot k G X : Type u) →ₗ[k] coindBot k G X :=
    (coindBotEquivPi k G X).symm.toLinearMap ∘ₗ LinearMap.single k (fun _ : G ↦ X) 1 ∘ₗ
      LinearMap.proj 1 ∘ₗ (coindBotEquivPi k G X).toLinearMap with hφ
  have hφ_coe : ∀ v : coindBot k G X, (φ v).val = Pi.single 1 (v.val 1) := fun v ↦ by
    rw [hφ, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, coindBotEquivPi_apply,
          LinearMap.proj_apply,
      LinearMap.single_apply, coindBotEquivPi_symm_apply_coe]
  refine ⟨φ, fun f ↦ Subtype.ext (funext fun h ↦ ?_)⟩
  -- The `g`-th summand is the function supported at `g⁻¹` with value `f g⁻¹`.
  have hval : ∀ g : G, (((coindBot k G X).ρ g) (φ (((coindBot k G X).ρ g⁻¹) f))).val h =
      if h * g = 1 then f.val g⁻¹ else 0 := fun g ↦ by
    rw [Representation.coe_coind_apply, hφ_coe, Representation.coe_coind_apply, one_mul,
      Pi.single_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, hval]
  rw [Finset.sum_eq_single h⁻¹ (fun g _ hg ↦ ite_eq_right fun H ↦ hg (eq_inv_of_mul_eq_one_right H))
    (fun H ↦ (H (Finset.mem_univ _)).elim)]
  simp

/-- For a finite group and any representation `M`, all Tate cohomology of
`M ⊗ Coind_⊥^G X` vanishes: the identity of `Coind_⊥^G X` is the norm of the projection onto the
functions supported at `1`. -/
theorem isZero_tensor_coindBot (M : Rep k G) (n : ℤ) :
    IsZero (tateCohomology (M ⊗ coindBot k G X) n) :=
  let ⟨φ, hφ⟩ := exists_forall_eq_sum_coindBot (k := k) (G := G) X
  isZero_tensor_of_forall_eq_sum φ hφ M n

/-- For a finite group and any representation `M`, all Tate cohomology of `M ⊗ Ind_⊥^G X`
vanishes. -/
theorem isZero_tensor_indBot (M : Rep k G) (n : ℤ) :
    IsZero (tateCohomology (M ⊗ indBot k G X) n) :=
  (isZero_tensor_coindBot X M n).of_iso
    ((tateCohomologyFunctor n).mapIso (whiskerLeftIso M (indBotIsoCoindBot X)))

/-- For a finite group and any representation `N`, all Tate cohomology of `Homₖ(Coind_⊥^G X, N)`
vanishes. -/
theorem isZero_ihom_coindBot (N : Rep k G) (n : ℤ) :
    IsZero (tateCohomology ((ihom (coindBot k G X)).obj N) n) :=
  let ⟨φ, hφ⟩ := exists_forall_eq_sum_coindBot (k := k) (G := G) X
  isZero_ihom_of_forall_eq_sum φ hφ N n

/-- For a finite group and any representation `N`, all Tate cohomology of `Homₖ(Ind_⊥^G X, N)`
vanishes. -/
theorem isZero_ihom_indBot (N : Rep k G) (n : ℤ) :
    IsZero (tateCohomology ((ihom (indBot k G X)).obj N) n) :=
  (isZero_ihom_coindBot X N n).of_iso ((tateCohomologyFunctor n).mapIso
    ((MonoidalClosed.internalHom.mapIso (indBotIsoCoindBot (k := k) (G := G) X).symm.op).app N))

end Fintype

section Restriction

variable (S : Subgroup G) [Fintype S] (X : Type u) [AddCommGroup X] [Module k X] (n : ℤ)

/-- For a finite subgroup `S` of a group `G`, all Tate cohomology of the restriction to `S` of a
representation coinduced from the trivial subgroup of `G` vanishes. -/
theorem isZero_res_coindBot : IsZero (tateCohomology (res S.subtype (coindBot k G X)) n) :=
  (isZero_coindBot (G := S) (G ⧸ S → X) n).of_iso
    ((tateCohomologyFunctor n).mapIso (resCoindBotIso S X))

/-- For a finite subgroup `S` of a group `G`, all Tate cohomology of the restriction to `S` of a
representation induced from the trivial subgroup of `G` vanishes. -/
theorem isZero_res_indBot : IsZero (tateCohomology (res S.subtype (indBot k G X)) n) :=
  (isZero_indBot (G := S) (G ⧸ S →₀ X) n).of_iso
    ((tateCohomologyFunctor n).mapIso (resIndBotIso S X))

omit X in
/-- For a finite subgroup `S` of a group `G`, all Tate cohomology of the restriction to `S` of the
left regular representation `k[G]` vanishes. -/
theorem isZero_res_leftRegular : IsZero (tateCohomology (res S.subtype (leftRegular k G)) n) :=
  (isZero_res_indBot S k n).of_iso
    ((tateCohomologyFunctor n).mapIso ((resFunctor S.subtype).mapIso indBotIsoLeftRegular.symm))

end Restriction

section QuotSMulTop

/-! ### Free representations modulo a scalar

This is the graded-piece step of Serre's computation of the Herbrand quotient of the units of a
local field (Serre, *Local class field theory*, VI §1.4). -/

variable {k : Type*} {G V : Type} [Group G] [Fintype G] [AddCommGroup V]

/-- If the identity of `ρ` is the norm `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))` of a `k`-linear map `φ`, then
all Tate cohomology of `ρ`, read as an integral representation, vanishes. -/
theorem isZero_restrictScalars_of_forall_eq_sum [Semiring k] [Module k V]
    {ρ : Representation k G V} (φ : V →ₗ[k] V) (hφ : ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x)))
    (n : ℤ) : IsZero (tateCohomology (Rep.of (ρ.restrictScalars ℤ)) n) :=
  isZero_of_forall_eq_sum (C := Rep.of _) (φ.restrictScalars ℤ) (fun x ↦ by simpa using hφ x) n

/-- If `ρ` is free of rank one over the group ring `k[G]`, then the identity of `ρ` is the norm
`x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))` of a `k`-linear map `φ`: the projection onto the coefficient of
`1 ∈ G`. -/
theorem exists_forall_eq_sum_of_equiv_leftRegular [Semiring k] [Module k V]
    {ρ : Representation k G V} (e : (Representation.leftRegular k G).Equiv ρ) :
    ∃ φ : V →ₗ[k] V, ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x)) := by
  classical
  refine ⟨e.toLinearMap ∘ₗ MonoidAlgebra.lsingle 1 ∘ₗ FunLike.evalLinearMap k (G →₀ k) 1 ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ e.symm.toLinearMap, fun x ↦ ?_⟩
  have he (g : G) (f : MonoidAlgebra k G) : e (Representation.leftRegular k G g f) = ρ g (e f) :=
    e.toIntertwiningMap.isIntertwining _ _ g f
  -- Writing `x = e f`, the `g`-th summand is `e (single g (f.coeff g))`.
  obtain ⟨f, rfl⟩ := e.surjective x
  have hf : f = ∑ g : G, MonoidAlgebra.single g (f.coeff g) := by
    ext h
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  conv_lhs => rw [hf, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [← he]

/-- If `ρ` is free of rank one over the group ring `k[G]`, then all Tate cohomology of `ρ`, read
as an integral representation, vanishes. -/
theorem isZero_restrictScalars_of_equiv_leftRegular [Semiring k] [Module k V]
    {ρ : Representation k G V} (e : (Representation.leftRegular k G).Equiv ρ) (n : ℤ) :
    IsZero (tateCohomology (Rep.of (ρ.restrictScalars ℤ)) n) :=
  let ⟨φ, hφ⟩ := exists_forall_eq_sum_of_equiv_leftRegular e
  isZero_restrictScalars_of_forall_eq_sum φ hφ n

variable [CommRing k] [Module k V] {ρ : Representation k G V}

/-- If the identity of `ρ` is the norm `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))` of a `k`-linear map `φ`, then
for every `r : k` all Tate cohomology of the reduction `V ⧸ r • V`, as an integral representation,
vanishes: its identity is the norm of the reduction of `φ`. -/
theorem isZero_restrictScalars_quotSMulTop_of_forall_eq_sum (φ : V →ₗ[k] V)
    (hφ : ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x))) (r : k) (n : ℤ) :
    IsZero (tateCohomology (Rep.of ((ρ.quotSMulTop r).restrictScalars ℤ)) n) :=
  isZero_restrictScalars_of_forall_eq_sum _ (ρ.quotSMulTop_forall_eq_sum φ hφ r) n

/-- **A free representation modulo a scalar has trivial Tate cohomology.** If `ρ` is free of rank
one over the group ring `k[G]`, then for every `r : k` all Tate cohomology of the reduction
`V ⧸ r • V`, a free module of rank one over `(k ⧸ (r))[G]`, read as an integral representation,
vanishes. Its identity is the norm of the reduction of the projection onto the coefficient of
`1 ∈ G`. -/
theorem isZero_restrictScalars_quotSMulTop_of_equiv_leftRegular
    (e : (Representation.leftRegular k G).Equiv ρ) (r : k) (n : ℤ) :
    IsZero (tateCohomology (Rep.of ((ρ.quotSMulTop r).restrictScalars ℤ)) n) :=
  let ⟨φ, hφ⟩ := exists_forall_eq_sum_of_equiv_leftRegular e
  isZero_restrictScalars_quotSMulTop_of_forall_eq_sum φ hφ r n

end QuotSMulTop

end TauCeti.TateCohomology
