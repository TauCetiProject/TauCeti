/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Contragredient
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Tensor.Basic
public import TauCeti.RepresentationTheory.GKModule.Trivial
public import TauCeti.RepresentationTheory.GKModule.Twist
public import TauCeti.RepresentationTheory.GKModule.Twist.PairCharacter
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.GKModule.Contragredient.Biduality

/-!
# Constructions on compatible `(𝔤, K)`-modules

Compatibility of a `(𝔤, K)`-module with a map `ι : Lie K → 𝔤` (`TauCeti.GKModule.IsCompatible`) is a
condition on matrix coefficients `g ↦ f (M.ρ g v)`, so it only has to be checked for `v` in a
spanning set, and it passes along injective and surjective morphisms. Hence `(𝔤, K)`-submodules,
quotients and direct sums of compatible modules are compatible. The twist of a compatible module
by a character `χ` of `K` is compatible when `χ` is smooth with zero differential at `1`, in
particular when `χ` is locally constant: a twist changes the action of `K` but not that of `𝔤`, so
the differential of `χ` has to vanish. More generally, the twist by a character of the pair `(𝔤, K)`
is compatible when the character of `K` is smooth and its differential at `1` is the character of
`𝔤` composed with `ι`.

## Main statements

* `TauCeti.GKModule.IsCompatible.of_span_eq_top`: compatibility may be checked on a spanning set.
* `TauCeti.GKModule.IsCompatible.of_separating`: one may test on separating functionals.
* `TauCeti.GKModule.IsCompatible.of_injective`, `TauCeti.GKModule.IsCompatible.of_surjective`:
  compatibility passes to the source of an injective morphism and to the target of a surjective
  one.
* `TauCeti.GKModule.IsCompatible.submodule`, `TauCeti.GKModule.IsCompatible.quotient`,
  `TauCeti.GKModule.IsCompatible.directSum`: submodules, quotients and direct sums.
* `TauCeti.GKModule.IsCompatible.contragredient`: the contragredient.
* `TauCeti.GKModule.isCompatible_trivial` gives compatibility for every `ι`.
* `TauCeti.GKModule.IsCompatible.tensor`: tensor products with the diagonal action.
* `TauCeti.GKModule.IsCompatible.charTwist`,
  `TauCeti.GKModule.IsCompatible.charTwist_of_isLocallyConstant`: twists by characters of `K`.
* `TauCeti.GKModule.IsCompatible.twist`: twists by characters of the pair `(𝔤, K)`.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing 𝔤]
  [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {W : Type*} [AddCommGroup W] [Module k W]
  [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}

/-- The function `φ` on `K` is smooth, with differential `c` at `1`. In this form the type of the
differential does not mention `φ 1`, so `φ` can be rewritten. -/
private def HasDifferential (φ : K → k) (c : GroupLieAlgebra I K → k) : Prop :=
  ContMDiff I 𝓘(ℝ, k) ∞ φ ∧
    ∀ X : GroupLieAlgebra I K, (mfderiv I 𝓘(ℝ, k) φ 1 X : TangentSpace 𝓘(ℝ, k) (φ 1)) = c X

private theorem HasDifferential.hasMFDerivAt {φ : K → k} {c : GroupLieAlgebra I K → k}
    (h : HasDifferential φ c) :
    HasMFDerivAt I 𝓘(ℝ, k) φ 1 (mfderiv I 𝓘(ℝ, k) φ 1) :=
  (h.1.mdifferentiable (by simp) 1).hasMFDerivAt

/-! The differentials take values in `TangentSpace 𝓘(ℝ, k) _`, which is `k` only up to
definitional unfolding, so `simp` does not apply the application lemmas to them; they are applied
below with the type `TangentSpace I 1 →L[ℝ] k` of the differentials given explicitly. -/

private theorem HasDifferential.add {φ ψ : K → k} {c d : GroupLieAlgebra I K → k}
    (hφ : HasDifferential φ c) (hψ : HasDifferential ψ d) :
    HasDifferential (fun g ↦ φ g + ψ g) fun X ↦ c X + d X :=
  ⟨hφ.1.add hψ.1, fun X ↦
    (DFunLike.congr_fun (hφ.hasMFDerivAt.add hψ.hasMFDerivAt).mfderiv X).trans <|
      (add_apply (F := TangentSpace I (1 : K) →L[ℝ] k) _ _ X).trans
        (congrArg₂ (fun a b : k ↦ a + b) (hφ.2 X) (hψ.2 X))⟩

private theorem HasDifferential.mul {φ ψ : K → k} {c d : GroupLieAlgebra I K → k}
    (hφ : HasDifferential φ c) (hψ : HasDifferential ψ d) :
    HasDifferential (fun g ↦ φ g * ψ g) fun X ↦ φ 1 • d X + ψ 1 • c X :=
  ⟨contDiff_mul.contMDiff.comp (hφ.1.prodMk_space hψ.1), fun X ↦
    (DFunLike.congr_fun (hφ.hasMFDerivAt.mul hψ.hasMFDerivAt).mfderiv X).trans <|
      (add_apply (F := TangentSpace I (1 : K) →L[ℝ] k) _ _ X).trans <|
        congrArg₂ (fun a b : k ↦ a + b)
          ((smul_apply (M := k) (F := TangentSpace I (1 : K) →L[ℝ] k) _ _ X).trans
            (congrArg (φ 1 • ·) (hψ.2 X)))
          ((smul_apply (M := k) (F := TangentSpace I (1 : K) →L[ℝ] k) _ _ X).trans
            (congrArg (ψ 1 • ·) (hφ.2 X)))⟩

private theorem HasDifferential.const (a : k) :
    HasDifferential (I := I) (fun _ : K ↦ a) fun _ ↦ 0 :=
  ⟨contMDiff_const, fun X ↦ (DFunLike.congr_fun mfderiv_const X).trans
    (zero_apply (F := TangentSpace I (1 : K) →L[ℝ] k) X)⟩

private theorem HasDifferential.const_mul {φ : K → k} {c : GroupLieAlgebra I K → k} (a : k)
    (hφ : HasDifferential φ c) : HasDifferential (fun g ↦ a * φ g) fun X ↦ a * c X := by
  simpa using (HasDifferential.const a).mul hφ

private theorem HasDifferential.sum {n : Type*} (s : Finset n) {φ : n → K → k}
    {c : n → GroupLieAlgebra I K → k} (h : ∀ i, HasDifferential (φ i) (c i)) :
    HasDifferential (fun g ↦ ∑ i ∈ s, φ i g) fun X ↦ ∑ i ∈ s, c i X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDifferential.const (I := I) (K := K) (0 : k)
  | insert i s hi hs => simpa only [Finset.sum_insert hi] using (h i).add hs

private theorem isCompatible_iff_hasDifferential :
    M.IsCompatible ι ↔ ∀ (f : Module.Dual k V) (v : V),
      HasDifferential (I := I) (fun g ↦ f (M.ρ g v)) fun X ↦ f ⁅ι X, v⁆ :=
  ⟨fun h f v ↦ ⟨h.contMDiff f v, h.mfderiv_apply f v⟩,
    fun h ↦ ⟨fun f v ↦ (h f v).1, fun f v ↦ (h f v).2⟩⟩

/-- The `(𝔤, K)`-module with both actions trivial is compatible with every `ι`. -/
@[simp]
theorem isCompatible_trivial {U : Type*} [AddCommGroup U] [Module k U] :
    (trivial Ad U).IsCompatible ι := by
  refine isCompatible_iff_hasDifferential.2 fun f u ↦ ?_
  simp only [trivial_ρ_apply, trivial_lie_zero, map_zero]
  exact HasDifferential.const (f u)

/-- **Compatibility may be checked on a spanning set** of vectors. -/
theorem IsCompatible.of_span_eq_top {S : Set V} (hS : Submodule.span k S = ⊤)
    (hsmooth : ∀ f : Module.Dual k V, ∀ v ∈ S, ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g v))
    (hderiv : ∀ f : Module.Dual k V, ∀ v ∈ S, ∀ X : GroupLieAlgebra I K,
      mfderiv I 𝓘(ℝ, k) (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆) :
    M.IsCompatible ι := by
  refine isCompatible_iff_hasDifferential.2 fun f v ↦ ?_
  induction (hS ▸ Submodule.mem_top : v ∈ Submodule.span k S) using Submodule.span_induction with
  | mem v hv => exact ⟨hsmooth f v hv, hderiv f v hv⟩
  | zero => simpa only [map_zero, lie_zero] using HasDifferential.const 0
  | add v w _ _ hv hw => simpa only [map_add, lie_add] using hv.add hw
  | smul c v _ hv => simpa only [map_smul, lie_smul, smul_eq_mul] using hv.const_mul c

/-- To check compatibility, it suffices to check smoothness of the matrix coefficients
and the differential identity for a point-separating family of linear forms. -/
theorem IsCompatible.of_separating {S : Set (Module.Dual k V)}
    (hS : ∀ v ≠ 0, ∃ f ∈ S, f v ≠ 0)
    (hsmooth : ∀ f ∈ S, ∀ v : V, ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g v))
    (hderiv : ∀ f ∈ S, ∀ (v : V) (X : GroupLieAlgebra I K),
      mfderiv I 𝓘(ℝ, k) (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆) :
    M.IsCompatible ι := by
  have hspan (v : V) (f : Module.Dual k V) (hf : f ∈ Submodule.span k S) :
      HasDifferential (I := I) (fun g ↦ f (M.ρ g v)) fun X ↦ f ⁅ι X, v⁆ := by
    induction hf using Submodule.span_induction with
    | mem f hf => exact ⟨hsmooth f hf v, hderiv f hf v⟩
    | zero => simpa using (HasDifferential.const (I := I) (K := K) (0 : k))
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.const_mul c
  have aux (f : Module.Dual k V) (v : V) (X : GroupLieAlgebra I K) :
      (ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g v)) ∧
        mfderiv I 𝓘(ℝ, k) (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆ := by
    let P := Submodule.span k (Set.range fun g ↦ M.ρ g v)
    have : FiniteDimensional k P := (M.ρ.isGFinite_iff v).mp (M.isGFinite v)
    obtain ⟨g, hg, agree⟩ :=
      f.exists_mem_span_eqOn (P ⊔ k ∙ ⁅ι X, v⁆) fun w _ hw ↦ hS w hw
    have he : (fun a ↦ f (M.ρ a v)) = fun a ↦ g (M.ρ a v) :=
      funext fun a ↦ (agree (Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_range_self a)))).symm
    rw [he, ← agree (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
    exact ⟨(hspan v g hg).1, (hspan v g hg).2 X⟩
  exact ⟨fun f v ↦ (aux f v 0).1, fun f v X ↦ (aux f v X).2⟩

/-- A `(𝔤, K)`-module with an injective morphism to a compatible one is compatible. -/
theorem IsCompatible.of_injective (hN : N.IsCompatible ι) (φ : Hom M N)
    (hφ : Function.Injective φ) : M.IsCompatible ι := by
  have key (f : Module.Dual k V) : ∃ f' : Module.Dual k W, ∀ v, f' (φ v) = f v := by
    obtain ⟨p, hp⟩ := φ.toLieModuleHom.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hφ)
    exact ⟨f ∘ₗ p, fun v ↦ congrArg f (DFunLike.congr_fun hp v)⟩
  refine isCompatible_iff_hasDifferential.2 fun f v ↦ ?_
  obtain ⟨f', hf'⟩ := key f
  simpa only [← hf', Hom.map_ρ_apply, Hom.map_lie] using
    isCompatible_iff_hasDifferential.1 hN f' (φ v)

/-- A `(𝔤, K)`-module that is the image of a compatible one is compatible. -/
theorem IsCompatible.of_surjective (hM : M.IsCompatible ι) (φ : Hom M N)
    (hφ : Function.Surjective φ) : N.IsCompatible ι := by
  refine isCompatible_iff_hasDifferential.2 fun f w ↦ ?_
  obtain ⟨v, rfl⟩ := hφ w
  simp only [← Hom.map_ρ_apply, ← Hom.map_lie]
  exact isCompatible_iff_hasDifferential.1 hM (f ∘ₗ φ.toLieModuleHom.toLinearMap) v

/-- A `(𝔤, K)`-submodule of a compatible `(𝔤, K)`-module is compatible. -/
theorem IsCompatible.submodule (hM : M.IsCompatible ι) (P : GKSubmodule M) :
    (M.submodule P).IsCompatible ι :=
  hM.of_injective P.incl P.incl_injective

omit [NormedAlgebra ℝ k] [Module ℝ 𝔤] [TopologicalSpace K] in
variable (M) in
/-- Every vector lies in a `K`-stable subspace with a finite basis whose coordinates are
restrictions of linear forms on `V`. -/
private theorem exists_basis_forall_dual_apply_eq (v : V) :
    ∃ (P : Subrepresentation M.ρ) (n : ℕ) (b : Module.Basis (Fin n) k P.toSubmodule)
      (c : Fin n → Module.Dual k V), v ∈ P ∧ ∀ i (w : P.toSubmodule), c i w = b.repr w i := by
  obtain ⟨P, hP, hv⟩ := (M.ρ.isGFinite_iff_exists_subrepresentation v).1 (M.isGFinite v)
  let b := Module.finBasis k P.toSubmodule
  choose c hc using fun i ↦ (b.coord i).exists_extend
  refine ⟨P, _, b, c, hv, fun i w ↦ ?_⟩
  rw [← b.coord_apply, ← hc, LinearMap.comp_apply, Submodule.subtype_apply]

/-- The matrix coefficients of a compatible `(𝔤, K)`-module composed with inversion are smooth. The
inversion of `K` need not be smooth. -/
private theorem IsCompatible.contMDiff_inv (hM : M.IsCompatible ι) (f : Module.Dual k V) (v : V) :
    ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g⁻¹ v) := by
  -- On a finite-dimensional `K`-stable subspace, `g⁻¹` acts by the inverse matrix.
  obtain ⟨P, n, b, c, hv, hc⟩ := exists_basis_forall_dual_apply_eq M v
  let A (g : K) := LinearMap.toMatrix b b (P.toRepresentation g)
  have hA (i j) : ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ A g i j := by
    have h (g : K) : c i (M.ρ g (b j)) = A g i j := by
      simp only [A, LinearMap.toMatrix_apply, ← hc, P.coe_toRepresentation_apply]
    simpa only [h] using hM.contMDiff (c i) (b j)
  have hmul (g : K) : A g⁻¹ * A g = 1 := by
    rw [← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel, map_one, LinearMap.toMatrix_one]
  let F (B : Fin n → Fin n → k) : k :=
    ∑ i, (∑ j, (Matrix.of B)⁻¹ i j * b.repr ⟨v, hv⟩ j) * f (b i)
  have hF (g : K) : ContDiffAt ℝ ∞ F (Matrix.of.symm (A g)) := by
    refine .sum fun i _ ↦ .mul (.sum fun j _ ↦ .mul ?_ contDiffAt_const) contDiffAt_const
    refine ContDiffAt.matrix_inv_apply (fun i j ↦ ?_) ?_ i j
    · simpa only [Matrix.of_apply] using
        (contDiff_apply_apply (𝕜 := ℝ) (E := k) i j).contDiffAt
    · rw [Equiv.apply_symm_apply]
      exact (Matrix.isUnit_det_of_left_inverse (hmul g)).ne_zero
  have hfF (g : K) : f (M.ρ g⁻¹ v) = F (Matrix.of.symm (A g)) := by
    have h (i) : ∑ j, (A g)⁻¹ i j * b.repr ⟨v, hv⟩ j =
        b.repr (P.toRepresentation g⁻¹ ⟨v, hv⟩) i := by
      rw [← Matrix.mulVec_apply_eq_sum, Matrix.inv_eq_left_inv (hmul g),
        LinearMap.toMatrix_mulVec_repr]
    rw [← P.coe_toRepresentation_apply g⁻¹ ⟨v, hv⟩,
      ← b.sum_repr (P.toRepresentation g⁻¹ ⟨v, hv⟩)]
    simp only [F, Equiv.apply_symm_apply, h, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      map_sum, map_smul, smul_eq_mul]
  have hAof : ContMDiff I 𝓘(ℝ, Fin n → Fin n → k) ∞ fun g ↦ Matrix.of.symm (A g) :=
    contMDiff_pi_module_iff.2 fun i ↦ contMDiff_pi_module_iff.2 fun j ↦ by
      simpa only [Matrix.of_symm_apply] using hA i j
  simp only [hfF]
  exact fun g ↦ ContMDiffAt.comp (g := F) g (hF g).contMDiffAt (hAof g)

/-- The matrix coefficients of a compatible `(𝔤, K)`-module composed with inversion: the
differential at `1` changes its sign. -/
private theorem IsCompatible.hasDifferential_inv (hM : M.IsCompatible ι) (f : Module.Dual k V)
    (v : V) : HasDifferential (I := I) (fun g ↦ f (M.ρ g⁻¹ v)) fun X ↦ -f ⁅ι X, v⁆ := by
  obtain ⟨P, n, b, c, hv, hc⟩ := exists_basis_forall_dual_apply_eq M v
  have hsum (w : P.toSubmodule) : ∑ i, c i w • (b i : V) = w := by
    simpa only [hc, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
      congrArg Subtype.val (b.sum_repr w)
  have hinv (g : K) : ∑ i, c i (M.ρ g⁻¹ v) • (b i : V) = M.ρ g⁻¹ v := by
    simpa only [P.coe_toRepresentation_apply] using hsum (P.toRepresentation g⁻¹ ⟨v, hv⟩)
  -- Differentiate `f v = ∑ i, f (M.ρ g (b i)) * c i (M.ρ g⁻¹ v)`.
  let d (i) (X : GroupLieAlgebra I K) : k := mfderiv I 𝓘(ℝ, k) (fun g ↦ c i (M.ρ g⁻¹ v)) 1 X
  have hd (i) : HasDifferential (I := I) (fun g ↦ c i (M.ρ g⁻¹ v)) (d i) :=
    ⟨hM.contMDiff_inv (c i) v, fun _ ↦ rfl⟩
  have h1 := HasDifferential.sum Finset.univ fun i ↦ (hd i).const_mul (f (b i))
  have h2 := HasDifferential.sum Finset.univ fun i ↦
    (isCompatible_iff_hasDifferential.1 hM f (b i)).mul (hd i)
  have e1 : (fun g ↦ ∑ i, f (b i) * c i (M.ρ g⁻¹ v)) = fun g ↦ f (M.ρ g⁻¹ v) :=
    funext fun g ↦ by
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congr(f $(hinv g))
  have e2 : (fun g ↦ ∑ i, f (M.ρ g (b i)) * c i (M.ρ g⁻¹ v)) = fun _ ↦ f v := funext fun g ↦ by
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, Representation.self_inv_apply] using
      congr(f (M.ρ g $(hinv g)))
  have e3 (X) : ∑ i, f ⁅ι X, (b i : V)⁆ * c i v = f ⁅ι X, v⁆ := by
    simpa only [lie_sum, lie_smul, map_sum, map_smul, smul_eq_mul, mul_comm] using
      congr(f ⁅ι X, $(hsum ⟨v, hv⟩)⁆)
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨h1.1, fun X ↦ (h1.2 X).trans ?_⟩
  have h3 : ∑ i, (f (M.ρ 1 (b i)) • d i X + c i (M.ρ 1⁻¹ v) • f ⁅ι X, (b i : V)⁆) = 0 :=
    (h2.2 X).symm.trans ((HasDifferential.const (f v)).2 X)
  have h4 : ∑ i, f (b i) * d i X = -f ⁅ι X, v⁆ := by
    simp only [map_one, inv_one, one_apply_eq_self, smul_eq_mul, Finset.sum_add_distrib,
      mul_comm (c _ v), e3] at h3
    exact eq_neg_of_add_eq_zero_left h3
  exact h4

/-- **The contragredient of a compatible `(𝔤, K)`-module is compatible.** As for the other
constructions, `K` need not be a Lie group. -/
theorem IsCompatible.contragredient [FiniteDimensional k 𝔤] (hM : M.IsCompatible ι) :
    M.contragredient.IsCompatible ι := by
  -- The evaluations at vectors separate the linear forms, and for them the matrix coefficients are
  -- `g ↦ f (M.ρ g⁻¹ v)`.
  let S : Set (Module.Dual k M.contragredientSubmodule) :=
    Set.range fun v ↦ (M.contragredientEval v : Module.Dual k M.contragredientSubmodule)
  have key : ∀ l ∈ S, ∀ f : M.contragredientSubmodule,
      HasDifferential (I := I) (fun g ↦ l (M.contragredient.ρ g f)) fun X ↦ l ⁅ι X, f⁆ := by
    rintro _ ⟨v, rfl⟩ f
    simpa [Module.Dual.transpose_apply] using hM.hasDifferential_inv (f : Module.Dual k V) v
  refine .of_separating (S := S) (fun f hf ↦ ?_) (fun l hl f ↦ (key l hl f).1)
    fun l hl f ↦ (key l hl f).2
  by_contra! h
  exact hf (Subtype.ext (LinearMap.ext fun v ↦ by simpa using h _ ⟨v, rfl⟩))

/-- The quotient of a compatible `(𝔤, K)`-module by a `(𝔤, K)`-submodule is compatible. -/
theorem IsCompatible.quotient (hM : M.IsCompatible ι) (P : GKSubmodule M) :
    (M.quotient P).IsCompatible ι :=
  hM.of_surjective P.mkQ P.mkQ_surjective

open DirectSum in
/-- A direct sum of compatible `(𝔤, K)`-modules, over any index set, is compatible. -/
theorem IsCompatible.directSum {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module k (V j)] [∀ j, LieRingModule 𝔤 (V j)] [∀ j, LieModule k 𝔤 (V j)]
    {M : ∀ j, GKModule Ad (V j)} (hM : ∀ j, (M j).IsCompatible ι) :
    (directSum M).IsCompatible ι := by
  classical
  have hρ (j : J) (g : K) (v : V j) :
      (GKModule.directSum M).ρ g (lof k J V j v) = lof k J V j ((M j).ρ g v) := by
    ext i
    rw [directSum_ρ_apply_apply, ← lmap_apply (fun i ↦ (M i).ρ g), lmap_lof]
  have hlie (j : J) (x : 𝔤) (v : V j) : ⁅x, lof k J V j v⁆ = lof k J V j ⁅x, v⁆ :=
    ((lieModuleOf k J 𝔤 V j).map_lie x v).symm
  have key (f : Module.Dual k (⨁ j, V j)) (j : J) (v : V j) : HasDifferential (I := I)
      (fun g ↦ f ((GKModule.directSum M).ρ g (lof k J V j v))) fun X ↦ f ⁅ι X, lof k J V j v⁆ := by
    simp only [hρ, hlie]
    exact isCompatible_iff_hasDifferential.1 (hM j) (f ∘ₗ lof k J V j) v
  refine .of_span_eq_top (S := ⋃ j, Set.range (lof k J V j)) ?_ ?_ ?_
  · refine eq_top_iff.2 fun v _ ↦ ?_
    induction v using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of j v => exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j, v, rfl⟩)
    | add v w hv hw => exact add_mem (hv Submodule.mem_top) (hw Submodule.mem_top)
  · rintro f _ ⟨_, ⟨j, rfl⟩, v, rfl⟩
    exact (key f j v).1
  · rintro f _ ⟨_, ⟨j, rfl⟩, v, rfl⟩
    exact (key f j v).2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Twists of compatible modules by characters of the pair**: the twist by `χ` is compatible if
the character of `K` is smooth and its differential at `1` is the character of `𝔤` composed with
`ι`. -/
theorem IsCompatible.twist (hM : M.IsCompatible ι) {χ : PairCharacter Ad}
    (hχ : ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ (χ.toMonoidHom g : k))
    (hχ' : ∀ X : GroupLieAlgebra I K,
      mfderiv I 𝓘(ℝ, k) (fun g ↦ (χ.toMonoidHom g : k)) 1 X = χ.toLieCharacter (ι X)) :
    (M.twist χ).IsCompatible ι := by
  refine isCompatible_iff_hasDifferential.2 fun f v ↦ ?_
  let f' : Module.Dual k V :=
    f ∘ₗ (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm.toLinearMap
  have hf (w : LieCharacterTwist χ.toLieCharacter V) : f w = f' w.ofTwist := by simp [f']
  have hχd : HasDifferential (I := I) (fun g ↦ (χ.toMonoidHom g : k))
      fun X ↦ χ.toLieCharacter (ι X) := ⟨hχ, hχ'⟩
  simpa [hf, mul_comm] using hχd.mul (isCompatible_iff_hasDifferential.1 hM f' v.ofTwist)

/-- **Twists of compatible modules**: the twist by a character `χ` of `K` is compatible if `χ` is
smooth with zero differential at `1`. The twist does not change the action of `𝔤`, so the
differential of `χ` has to vanish. -/
theorem IsCompatible.charTwist (hM : M.IsCompatible ι) {χ : K →* kˣ}
    (hχ : ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ (χ g : k))
    (hχ' : mfderiv I 𝓘(ℝ, k) (fun g ↦ (χ g : k)) 1 = 0) : (M.charTwist χ).IsCompatible ι := by
  rw [← PairCharacter.toMonoidHom_ofMonoidHom (Ad := Ad) χ] at hχ hχ'
  refine (hM.twist (χ := .ofMonoidHom χ) hχ fun X ↦ ?_).of_surjective
    (M.twistOfMonoidHom χ) (M.twistOfMonoidHom_bijective χ).2
  exact (DFunLike.congr_fun hχ' X).trans
    ((zero_apply (F := TangentSpace I (1 : K) →L[ℝ] k) X).trans (by simp))

/-- The twist of a compatible module by a locally constant character of `K` is compatible. For
`K = O(2)` this applies to the determinant. -/
theorem IsCompatible.charTwist_of_isLocallyConstant (hM : M.IsCompatible ι) {χ : K →* kˣ}
    (hχ : IsLocallyConstant χ) : (M.charTwist χ).IsCompatible ι := by
  have h (g : K) : (fun g ↦ (χ g : k)) =ᶠ[nhds g] fun _ ↦ (χ g : k) :=
    (hχ.eventually_eq g).mono fun _ hg ↦ congrArg Units.val hg
  exact hM.charTwist (fun g ↦ contMDiffAt_const.congr_of_eventuallyEq (h g))
    ((h 1).mfderiv_eq.trans mfderiv_const)

open scoped TensorProduct in
/-- The diagonal tensor product of compatible modules is compatible.
Neither factor needs to be finite-dimensional. -/
theorem IsCompatible.tensor (hM : M.IsCompatible ι) (hN : N.IsCompatible ι) :
    (M.tensor N).IsCompatible ι := by
  -- Products of linear forms separate tensors. On pure tensors we use the product rule.
  let F (f : Module.Dual k V) (g : Module.Dual k W) : Module.Dual k (V ⊗[k] W) :=
    (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f g
  have h (f : Module.Dual k V) (g : Module.Dual k W) (x : V ⊗[k] W) :
      HasDifferential (I := I) (fun a ↦ F f g ((M.tensor N).ρ a x))
        fun X ↦ F f g ⁅ι X, x⁆ := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add, lie_add] using hx.add hy
    | tmul v w =>
      have hp := (isCompatible_iff_hasDifferential.mp hM f v).mul
        (isCompatible_iff_hasDifferential.mp hN g w)
      simpa only [F, tensor_ρ_apply_tmul, TensorProduct.LieModule.lie_tmul_right,
        map_add, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
        TensorProduct.lid_tmul, smul_eq_mul, map_one, one_apply_eq_self, mul_comm, add_comm]
        using hp
  apply IsCompatible.of_separating (S := Set.range (Function.uncurry F))
  · intro x hx
    by_contra! hn
    apply hx
    refine tensor_eq_zero_of_forall_lid_map_eq_zero (fun f : Module.Dual k V ↦ f)
      (fun g : Module.Dual k W ↦ g) (fun v ↦ (Module.forall_dual_apply_eq_zero_iff k v).mp)
      (fun w ↦ (Module.forall_dual_apply_eq_zero_iff k w).mp) x fun f g ↦ ?_
    exact hn (F f g) ⟨(f, g), rfl⟩
  · rintro _ ⟨⟨f, g⟩, rfl⟩ x
    exact (h f g x).1
  · rintro _ ⟨⟨f, g⟩, rfl⟩ x
    exact (h f g x).2

end TauCeti.GKModule
