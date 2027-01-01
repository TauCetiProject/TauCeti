/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.WeilDeligne.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Restriction
public import TauCeti.RepresentationTheory.WeilDeligne.Special
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Dual
import TauCeti.LinearAlgebra.End.MonodromyFiltration.TensorProduct
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist
import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic

/-!
# Pure Weil–Deligne parameters

Let `(V, r, N)` be a raw Weil–Deligne parameter (`TauCeti.WeilDeligneParameter`) of a group `W`
with arithmetic degree `deg`, over a field `E` of characteristic zero, with Frobenius scaling the
natural number `q`. A *geometric Frobenius lift* is an element `Φ` of degree `-1`; it satisfies
`r(Φ) N r(Φ)⁻¹ = q⁻¹ N`, so `N` lowers the weights of the eigenvalues of `r(Φ)` by `2`.
Following Deligne, the parameter is *pure of weight `w`* (`TauCeti.WeilDeligneParameter.IsPure`)
if for every geometric Frobenius lift `Φ` the eigenvalues of `r(Φ)` on the graded piece `grₐ` of
the monodromy filtration of `N`, centred at `0`, are Weil `q`-numbers of weight `w + a`. This is
the arithmetic notion: algebraicity and the absolute values of all complex conjugates are part of
the condition.

When `N = 0` the monodromy filtration has a single graded piece, in degree `0`, and purity of
weight `w` means that every geometric Frobenius lift is pure of weight `w` in the sense of
`TauCeti.IsPure`. In general the underlying Frobenius module of a pure parameter is not pure: for
`q ≥ 2`, the special parameter `Sp(n)` (`TauCeti.WeilDeligneParameter.special`) has Frobenius
weights `0, -2, …, -2 (n - 1)` and is pure of weight `1 - n`, the eigenvector `eᵢ` of weight `-2 i`
spanning the graded piece of degree `n - 1 - 2 i`. Purity is invariant under isomorphism, and a
direct sum is pure of weight `w` exactly when both summands are. Weights add under tensor products
and change sign under duals. A direct summand of a pure parameter is pure of the same weight, but a
subobject or a quotient need not be: the kernel of `N` on `Sp(2)`, for `q ≥ 2`, is pure of weight
`-2` and the quotient by it is pure of weight `0`, while `Sp(2)` is pure of weight `-1`.

If the inertia image is finite, purity can be read off the weight decomposition of `V` under one
geometric Frobenius lift: the parameter is pure of weight `w` exactly when the weight parts span `V`
and `N ^ j` maps the part of weight `w + j` isomorphically onto the part of weight `w - j` for all
`j ≥ 0`.

## Main definitions

* `TauCeti.WeilDeligneParameter.IsPure D w`: every geometric Frobenius lift is pure of weight `w`
  on the graded pieces of the monodromy filtration of `N`.
* `TauCeti.WeilDeligneParameter.HasPureGradedPieces D Fil`: the filtration `Fil` is stable, and its
  graded piece of degree `i` is pure of weight `i`, for every `i`.

## Main results

* `TauCeti.WeilDeligneParameter.IsPure.unique`: on a nonzero space, the weight of a pure parameter
  is unique as soon as a geometric Frobenius lift exists.
* `TauCeti.WeilDeligneParameter.isPure_iff_of_N_eq_zero`: without monodromy, purity is purity
  of the geometric Frobenius lifts.
* `TauCeti.WeilDeligneParameter.Iso.isPure_iff`: purity is invariant under isomorphism.
* `TauCeti.WeilDeligneParameter.Iso.hasPureGradedPieces_iff`: an isomorphism of parameters carries
  filtrations with pure graded pieces to filtrations with pure graded pieces.
* `TauCeti.WeilDeligneParameter.isPure_baseChange_iff`: purity is preserved and reflected by
  extension of the coefficient field.
* `TauCeti.WeilDeligneParameter.HasPureGradedPieces.isGradedPure_of_forall_N_eq_zero`: if the
  monodromy of every graded piece vanishes, a geometric Frobenius lift is pure on the graded pieces.
* `TauCeti.WeilDeligneParameter.isPure_prod_iff`: a direct sum is pure of weight `w` exactly when
  both summands are.
* `TauCeti.WeilDeligneParameter.map_N_weightPart_r_le`: the monodromy operator carries the part of
  weight `k` of `r(x)` into the part of weight `k + 2 deg x`.
* `TauCeti.WeilDeligneParameter.isPure_iff_isMonodromyGrading`: with finite inertia image, a
  parameter is pure of weight `w` exactly when the weight parts of one geometric Frobenius lift are
  a monodromy grading of `N` centred at `w`.
* `TauCeti.WeilDeligneParameter.IsPure.isMonodromyGrading`: the weight parts of a geometric
  Frobenius lift of a pure parameter of weight `w` are a monodromy grading of `N` centred at `w`.
* `TauCeti.WeilDeligneParameter.IsPure.of_surjective_of_injective`: a quotient of a parameter pure
  of weight `w` that embeds in another one is pure of weight `w`.
* `TauCeti.WeilDeligneParameter.Iso.isMonodromyGrading_iotaWeightPart_iff`: for the weights at one
  embedding of the coefficients into `ℂ`, the monodromy grading is invariant under isomorphism.
* `TauCeti.WeilDeligneParameter.isPure_restrict_iff`: with finite inertia image, purity is invariant
  under restriction to the Weil group of a finite extension.
* `TauCeti.WeilDeligneParameter.isPure_iff_forall_restrict_zpowersHom`: with no assumption on the
  inertia image, purity can be tested on the cyclic groups generated by the `f`-th powers of the
  geometric Frobenius lifts.
* `TauCeti.WeilDeligneParameter.isPure_twist_iff`: twisting by a character whose values at the
  geometric Frobenius lifts are Weil `q`-numbers of weight `m` adds `m` to the weight.
* `TauCeti.WeilDeligneParameter.IsPure.tensor`, `TauCeti.WeilDeligneParameter.isPure_dual_iff`:
  weights add under tensor products and change sign under duals.
* `TauCeti.WeilDeligneParameter.isPure_of_sum_comp_eq_id`: a direct summand of a finite direct sum
  of parameters pure of weight `w` is pure of weight `w`.
* `TauCeti.WeilDeligneParameter.isPure_iff_forall_isPure_subrepresentation`: purity can be tested on
  the summands of a decomposition into stable subspaces.
* `TauCeti.WeilDeligneParameter.isPure_special`: for `q ≥ 2`, `Sp(n)` is pure of weight `1 - n`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), §1.
-/

public section

open Module

namespace TauCeti.WeilDeligneParameter

variable {E W V V' : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V'] [Module E V']
  [FiniteDimensional E V'] {deg : W →* Multiplicative ℤ} {q : ℕ} {w : ℤ}

/-- A raw Weil–Deligne parameter is **pure of weight `w`** if every geometric Frobenius lift `Φ`,
that is every element of degree `-1`, is pure of weight `w` on the graded pieces of the monodromy
filtration of `N`: the eigenvalues of `r(Φ)` on `grₐ` are Weil `q`-numbers of weight `w + a`
(Deligne, *Weil II*, §1.6). -/
def IsPure (D : WeilDeligneParameter E W V deg q) (w : ℤ) : Prop :=
  ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) →
    IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ)

/-- Unfolded form of the definition of purity. -/
theorem isPure_iff {D : WeilDeligneParameter E W V deg q} :
    D.IsPure w ↔ ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) →
      IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ) :=
  Iff.rfl

/-- A pure parameter of weight `w` is pure of weight `w` at every geometric Frobenius lift. -/
theorem IsPure.isGradedPure {D : WeilDeligneParameter E W V deg q} (h : D.IsPure w) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ) :=
  h Φ hΦ

/-- A parameter on the zero space is pure of every weight. -/
@[simp]
theorem isPure_of_subsingleton [Subsingleton V] (D : WeilDeligneParameter E W V deg q) :
    D.IsPure w :=
  fun _ _ ↦ isGradedPure_of_subsingleton

/-- **The weight of a pure parameter is unique** on a nonzero space, as soon as there is a
geometric Frobenius lift. -/
theorem IsPure.unique [Nontrivial V] {D : WeilDeligneParameter E W V deg q} {w' : ℤ}
    (h : D.IsPure w) (h' : D.IsPure w') {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    w = w' := by
  obtain ⟨d, hd⟩ := D.isNilpotent_N
  have hd' : D.N ^ (d + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ d) hd
  exact (h Φ hΦ).unique (h' Φ hΦ) (a := -d - 1) (b := d) (by omega)
    (D.N.monodromyFiltration_eq_bot_of_le hd' le_rfl)
    (D.N.monodromyFiltration_eq_top_of_le hd' le_rfl)

/-- **Purity without monodromy.** If `N = 0`, the parameter is pure of weight `w` exactly when
every geometric Frobenius lift is pure of weight `w`. -/
theorem isPure_iff_of_N_eq_zero {D : WeilDeligneParameter E W V deg q} (hN : D.N = 0) :
    D.IsPure w ↔ ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) → TauCeti.IsPure (q : ℝ) w (D.r Φ) := by
  rw [isPure_iff, hN]
  refine forall₂_congr fun _ _ ↦ ?_
  rw [isGradedPure_iff_isPure_of_eq_bot_of_eq_top
    (fun _ ↦ Module.End.monodromyFiltration_zero_eq_bot_of_neg)
    (fun _ ↦ Module.End.monodromyFiltration_zero_eq_top_of_nonneg), add_zero]

/-- **Purity is invariant under isomorphism.** -/
theorem Iso.isPure_iff {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} (f : Iso D D') : D.IsPure w ↔ D'.IsPure w := by
  rw [f.eq_transport]
  refine forall₂_congr fun Φ _ ↦ ?_
  rw [transport_r, transport_N, LinearEquiv.conjAlgEquiv_apply, LinearEquiv.conjAlgEquiv_apply,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply,
    ← LinearEquiv.conj_apply, funext (D.N.monodromyFiltration_conj f.toLinearEquiv),
    isGradedPure_conj_iff]

/-- **Purity is invariant under extension of scalars**: a parameter is pure of weight `w` exactly
when its scalar extension to a field `E'` over `E` is. -/
@[simp]
theorem isPure_baseChange_iff {D : WeilDeligneParameter E W V deg q} (E' : Type*) [Field E']
    [Algebra E E'] [Algebra ℚ E'] : (D.baseChange E').IsPure w ↔ D.IsPure w := by
  refine forall₂_congr fun Φ _ ↦ ?_
  rw [baseChange_N, baseChange_r, Representation.baseChange_apply,
    funext (D.N.monodromyFiltration_baseChange E'), isGradedPure_baseChange_iff]

/-- **Purity of a direct sum.** A direct sum of parameters is pure of weight `w` exactly when both
summands are. -/
@[simp]
theorem isPure_prod_iff {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} :
    (D.prod D').IsPure w ↔ D.IsPure w ∧ D'.IsPure w := by
  simp only [isPure_iff, prod_N, prod_r, Representation.prod_apply, ← forall_and]
  rw [funext (D.N.monodromyFiltration_prodMap D'.N)]
  exact forall₂_congr fun _ _ ↦ isGradedPure_prodMap_iff

omit [Algebra ℚ E] [FiniteDimensional E V] in
/-- The Weil action preserves the monodromy filtration, because it scales the monodromy. -/
theorem monodromyFiltration_le_comap_r (D : WeilDeligneParameter E W V deg q) (x : W) (a : ℤ) :
    D.N.monodromyFiltration a ≤ (D.N.monodromyFiltration a).comap (D.r x) := by
  rw [← Submodule.map_le_iff_le_comap]
  by_cases hc : (q : E) ^ (deg x).toAdd = 0
  · -- In this case `r(x) N = 0`, so the monodromy vanishes.
    have hN : D.N = 0 := LinearMap.ext fun v ↦ (D.r.apply_bijective x).injective <| by
      simpa [hc] using LinearMap.congr_fun (D.r_mul_N x) v
    exact Module.End.map_monodromyFiltration_le_of_comp_eq (by simp [hN]) a
  · -- Otherwise `r(x)` intertwines `N` with a nonzero multiple of `N`, with the same filtration.
    refine (Module.End.map_monodromyFiltration_le_of_comp_eq (N' := (q : E) ^ (deg x).toAdd • D.N)
      ?_ a).trans_eq (by rw [D.N.monodromyFiltration_smul hc])
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, D.r_mul_N, smul_mul_assoc]

/-- **Purity on cyclic subgroups.** For `f ≠ 0`, a parameter is pure of weight `w` exactly when for
every geometric Frobenius lift `Φ` its restriction to `ℤ` along `n ↦ Φ ^ (f n)`, a parameter for
`q ^ f`, is pure of weight `w`. The generator `1` of `ℤ` has degree `-1`. -/
theorem isPure_iff_forall_restrict_zpowersHom {D : WeilDeligneParameter E W V deg q} {f : ℕ}
    (hf : f ≠ 0) : D.IsPure w ↔ ∀ (Φ : W) (hΦ : deg Φ = Multiplicative.ofAdd (-1)),
      (D.restrict (deg' := zpowersHom _ (Multiplicative.ofAdd (-1))) (zpowersHom W (Φ ^ f))
        continuous_of_discreteTopology f fun n ↦ by simp [hΦ, mul_comm]).IsPure w := by
  refine forall₂_congr fun Φ hΦ ↦ ?_
  have h1 (n : Multiplicative ℤ) : zpowersHom _ (Multiplicative.ofAdd (-1 : ℤ)) n =
      Multiplicative.ofAdd (-1) ↔ n = Multiplicative.ofAdd 1 := by
    rw [zpowersHom_apply, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff,
      ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, smul_eq_mul]
    omega
  simp only [isPure_iff, h1, forall_eq, restrict_N, restrict_r_apply, Nat.cast_pow]
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, map_pow,
    isGradedPure_pow_iff (D.monodromyFiltration_le_comap_r Φ) hf (Nat.cast_nonneg q)]

/-- **Purity of a twist.** If the values of `χ` at the geometric Frobenius lifts are Weil
`q`-numbers of weight `m`, then the twist of a parameter by `χ` is pure of weight `m + w` exactly
when the parameter is pure of weight `w`. -/
theorem isPure_twist_iff [SeparatelyContinuousMul W] {D : WeilDeligneParameter E W V deg q}
    {χ : W →* Eˣ} {hχ : IsOpen (χ.ker : Set W)} {m : ℤ}
    (h : ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) → IsWeilNumber (q : ℝ) m (χ Φ : E)) :
    (D.twist χ hχ).IsPure (m + w) ↔ D.IsPure w := by
  refine forall₂_congr fun Φ hΦ ↦ ?_
  have hr : (D.twist χ hχ).r Φ = (χ Φ : E) • D.r Φ := LinearMap.ext fun v ↦ by simp
  rw [twist_N, hr, isGradedPure_smul_iff (h Φ hΦ)]

/-! ### Purity in terms of the weight parts -/

section WeightPart

/-- The monodromy operator carries the weight-`k` part of `r(x)` into the part of weight
`k + 2 deg x`. For a geometric Frobenius lift it lowers the weight by two. -/
theorem map_N_weightPart_r_le (D : WeilDeligneParameter E W V deg q) (x : W) (k : ℤ) :
    (weightPart (q : ℝ) k (D.r x)).map D.N ≤
      weightPart (q : ℝ) (2 * (deg x).toAdd + k) (D.r x) := by
  by_cases hq : 1 < q
  · have hb := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq)
      (deg x).toAdd
    simp only [Rat.cast_natCast] at hb
    rw [← weightPart_smul hb]
    refine D.N.map_weightPart_le ?_
    rw [← Module.End.mul_eq_comp, D.r_mul_N, LinearMap.comp_smul, Module.End.mul_eq_comp]
  · -- For `q ≤ 1` there are no Weil `q`-numbers, so the weight parts vanish.
    rw [weightPart_eq_bot_iff.2 fun α _ hα ↦ hq (by exact_mod_cast hα.one_lt), Submodule.map_bot]
    exact bot_le

variable {D : WeilDeligneParameter E W V deg q} {Φ : W}

/-- For a pure parameter of weight `w`, the weight parts of a geometric Frobenius lift are a
monodromy grading of `N` centred at `w`.

In particular the weights which occur are symmetric about `w`
(`Module.End.IsMonodromyGrading.eq_bot_iff_of_add_eq`), and if the weight `w + r` occurs, then the
weights `w + r`, `w + r - 2`, …, `w - r` all occur (`Module.End.IsMonodromyGrading.eq_bot_of_le`).
So some Weil actions have no pure completion: a geometric Frobenius lift acting by `diag(1, q²)` has
the weights `0` and `4`, so a pure completion would have weight `w = 2`, and the weight `2` would
occur too. -/
theorem IsPure.isMonodromyGrading (h : D.IsPure w) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    D.N.IsMonodromyGrading w fun k ↦ weightPart (q : ℝ) k (D.r Φ) :=
  (isGradedPure_monodromyFiltration_iff_isMonodromyGrading D.isNilpotent_N fun k ↦
    (D.map_N_weightPart_r_le Φ k).trans_eq (by rw [hΦ, toAdd_ofAdd]; ring_nf)).1 (h.isGradedPure hΦ)

/-- **Purity between a quotient and a subobject.** If `D` is a quotient of a parameter `D₁` and
embeds in a parameter `D₂`, both pure of weight `w`, then `D` is pure of weight `w`. Quotients alone
and subobjects alone need not be pure: `Sp(2)` has one-dimensional ones of a different weight. -/
theorem IsPure.of_surjective_of_injective {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [FiniteDimensional E V₁] [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {D₁ : WeilDeligneParameter E W V₁ deg q} {D₂ : WeilDeligneParameter E W V₂ deg q}
    (h₁ : D₁.IsPure w) (h₂ : D₂.IsPure w) (p : Hom D₁ D) (hp : Function.Surjective p)
    (i : Hom D D₂) (hi : Function.Injective i) : D.IsPure w := fun Φ hΦ ↦
  (isGradedPure_monodromyFiltration_iff_isMonodromyGrading D.isNilpotent_N fun k ↦
    (D.map_N_weightPart_r_le Φ k).trans_eq (by rw [hΦ, toAdd_ofAdd]; ring_nf)).2 <|
  (h₁.isMonodromyGrading hΦ).of_surjective_of_injective (h₂.isMonodromyGrading hΦ) hp p.comp_N
    (fun _ ↦ LinearMap.map_weightPart_le _ (p.comp_r Φ).symm) hi i.comp_N
    fun _ ↦ LinearMap.map_weightPart_le _ (i.comp_r Φ).symm

omit [Algebra ℚ E] in
private theorem isMonodromyGrading_iotaWeightPart_of_iso
    {D' : WeilDeligneParameter E W V' deg q} (f : Iso D D') {ι : E →+* ℂ} {x : W}
    (h : D.N.IsMonodromyGrading w fun k ↦ iotaWeightPart ι q k (D.r x)) :
    D'.N.IsMonodromyGrading w fun k ↦ iotaWeightPart ι q k (D'.r x) :=
  h.of_surjective_of_injective h f.toLinearEquiv.surjective f.comp_N
    (fun _ ↦ LinearMap.map_iotaWeightPart_le _ (f.comp_r x).symm) f.symm.toLinearEquiv.injective
    f.symm.comp_N fun _ ↦ LinearMap.map_iotaWeightPart_le _ (f.symm.comp_r x).symm

omit [Algebra ℚ E] in
/-- **Weights at one embedding are invariant under isomorphism.** Let `ι : E → ℂ` be an embedding
and let `x` be an element of the group. The `ι`-weight parts of the action of `x` at the integers
are a monodromy grading of `N` for a parameter exactly when they are for an isomorphic one. -/
theorem Iso.isMonodromyGrading_iotaWeightPart_iff {D' : WeilDeligneParameter E W V' deg q}
    (f : Iso D D') (ι : E →+* ℂ) (x : W) :
    (D.N.IsMonodromyGrading w fun k ↦ iotaWeightPart ι q k (D.r x)) ↔
      D'.N.IsMonodromyGrading w fun k ↦ iotaWeightPart ι q k (D'.r x) :=
  ⟨isMonodromyGrading_iotaWeightPart_of_iso f, isMonodromyGrading_iotaWeightPart_of_iso f.symm⟩

/-- **Purity in terms of weights.** A parameter with finite inertia image is pure of weight `w`
exactly when, for one geometric Frobenius lift `Φ`, the parts of `V` on which `r(Φ)` has weight `k`
span `V` and `N ^ j` maps the part of weight `w + j` isomorphically onto the part of weight `w - j`
for every `j ≥ 0`. -/
theorem isPure_iff_isMonodromyGrading (hI : (D.r '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    D.IsPure w ↔ D.N.IsMonodromyGrading w fun k ↦ weightPart (q : ℝ) k (D.r Φ) := by
  refine ⟨fun h ↦ h.isMonodromyGrading hΦ, fun h ↦ isPure_iff.2 fun Φ' hΦ' ↦ ?_⟩
  simp only [Representation.weightPart_apply_eq_of_finite_image_ker hI (hΦ.trans hΦ'.symm)] at h
  exact (isGradedPure_monodromyFiltration_iff_isMonodromyGrading D.isNilpotent_N h.map_le).2 h

/-- A nonzero pure parameter with a geometric Frobenius lift can only exist for `q > 1`. -/
theorem IsPure.one_lt [Nontrivial V] (h : D.IsPure w) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    1 < q := by
  by_contra hq
  refine top_ne_bot (α := Submodule E V) ?_
  rw [← (h.isMonodromyGrading hΦ).isInternal.submodule_iSup_eq_top, iSup_eq_bot]
  exact fun k ↦ weightPart_eq_bot_iff.2 fun α _ hα ↦ hq (by exact_mod_cast hα.one_lt)

/-- **Purity is invariant under restriction.** Let `ι : W' → W` multiply degrees by `f ≠ 0`, as for
the Weil group of a finite extension of residue degree `f`, and let both groups contain a geometric
Frobenius lift. A parameter with finite inertia image is pure of weight `w` exactly when its
restriction, a parameter for `q ^ f`, is. -/
theorem isPure_restrict_iff {W' : Type*} [Group W'] [TopologicalSpace W']
    {deg' : W' →* Multiplicative ℤ} (hI : (D.r '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    {ι : W' →* W} {hι : Continuous ι} {f : ℕ} (hf0 : f ≠ 0)
    {hf : ∀ w, (deg (ι w)).toAdd = f * (deg' w).toAdd} {Φ' : W'}
    (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) :
    (D.restrict ι hι f hf).IsPure w ↔ D.IsPure w := by
  have hdeg : deg (ι Φ') = deg (Φ ^ f) := by
    apply Multiplicative.toAdd.injective
    rw [hf, hΦ', map_pow, hΦ, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  rw [isPure_iff_isMonodromyGrading hI hΦ, isPure_iff_isMonodromyGrading (hI.subset ?_) hΦ']
  · simp only [restrict_N, restrict_r_apply, Nat.cast_pow,
      Representation.weightPart_apply_eq_of_finite_image_ker hI hdeg, map_pow,
      weightPart_pow hf0 (Nat.cast_nonneg q)]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ι x, ker_le_comap_ker_of_deg hf hx, (restrict_r_apply D x).symm⟩

end WeightPart

/-- **Purity of a tensor product.** If `D` is pure of weight `w` and `D'` is pure of weight `w'`,
then `D ⊗ D'` is pure of weight `w + w'` (Deligne, *Weil II*, (1.6.9)): the monodromy filtration of
`N ⊗ 1 + 1 ⊗ N'` is the tensor product of the two monodromy filtrations. -/
theorem IsPure.tensor [SeparatelyContinuousMul W] {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} {w' : ℤ} (h : D.IsPure w) (h' : D'.IsPure w') :
    (D.tensor D').IsPure (w + w') := by
  have : CharZero E := algebraRat.charZero E
  intro Φ hΦ
  rw [tensor_N, funext (Module.End.monodromyFiltration_rTensor_add_lTensor D.isNilpotent_N
    D'.isNilpotent_N), tensor_r, Representation.tprod_apply]
  exact (h Φ hΦ).tensorProduct (h' Φ hΦ)

/-- **Purity of a dual.** The dual of a parameter pure of weight `w` is pure of weight `-w`: the
monodromy filtration of `-Nᵗ` is the dual filtration, and a geometric Frobenius lift `Φ` acts by the
transpose of `r(Φ)⁻¹`. -/
theorem IsPure.dual {D : WeilDeligneParameter E W V deg q} (h : D.IsPure w) :
    D.dual.IsPure (-w) := by
  intro Φ hΦ
  have hneg := Module.End.monodromyFiltration_neg
    (D.N.dualMap : Module.End E (Module.Dual E V))
  rw [dual_N, hneg, funext (Module.End.monodromyFiltration_dualMap D.isNilpotent_N),
    dual_r, Representation.dual_apply]
  exact (h Φ hΦ).dualMap (by rw [← map_mul, inv_mul_cancel, map_one])

/-- The dual of a parameter is pure of weight `w` exactly when the parameter is pure of
weight `-w`. -/
@[simp]
theorem isPure_dual_iff {D : WeilDeligneParameter E W V deg q} : D.dual.IsPure w ↔ D.IsPure (-w) :=
  ⟨fun h ↦ D.dualDualIso.isPure_iff.2 h.dual, fun h ↦ by simpa using h.dual⟩

/-- **Purity from a decomposition of the identity.** Let `uᵢ : Dᵢ → D` and `vᵢ : D → Dᵢ` be
morphisms of parameters with `∑ uᵢ (vᵢ x) = x` for all `x`. If every `Dᵢ` is pure of weight `w`,
then so is `D`. With one index this says that a direct summand of a pure parameter is pure. -/
theorem isPure_of_sum_comp_eq_id {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module E (V i)] [∀ i, FiniteDimensional E (V i)]
    {D : ∀ i, WeilDeligneParameter E W (V i) deg q} {D' : WeilDeligneParameter E W V' deg q}
    (h : ∀ i, (D i).IsPure w) (u : ∀ i, Hom (D i) D') (v : ∀ i, Hom D' (D i))
    (huv : ∀ x, ∑ i, u i (v i x) = x) : D'.IsPure w := by
  intro Φ hΦ
  refine IsGradedPure.of_sum_comp_eq_id (fun i ↦ h i Φ hΦ) (fun i ↦ (u i).toLinearMap)
    (fun i ↦ (v i).toLinearMap) (fun i a ↦ ?_) (fun i a ↦ ?_)
    (fun i ↦ ((u i).isIntertwining' Φ).symm) ?_
  · exact Submodule.map_le_iff_le_comap.1
      (Module.End.map_monodromyFiltration_le_of_comp_eq (u i).comp_N a)
  · exact Submodule.map_le_iff_le_comap.1
      (Module.End.map_monodromyFiltration_le_of_comp_eq (v i).comp_N a)
  · exact LinearMap.ext fun x ↦ by simpa using huv x

/-- **Purity on the summands of a stable decomposition.** If `V` is the direct sum of subspaces
`U i` stable under the Weil action and the monodromy, a parameter on `V` is pure of weight `w`
exactly when its restriction to every `U i` is. -/
theorem isPure_iff_forall_isPure_subrepresentation [SeparatelyContinuousMul W]
    {D : WeilDeligneParameter E W V deg q} {ι : Type*} [DecidableEq ι] {U : ι → Submodule E V}
    (hU : DirectSum.IsInternal U) (hr : ∀ x i, U i ≤ (U i).comap (D.r x))
    (hN : ∀ i, U i ≤ (U i).comap D.N) :
    D.IsPure w ↔ ∀ i, (D.subrepresentation (U i) (fun x ↦ hr x i) (hN i)).IsPure w := by
  -- The projections to the summands are morphisms of parameters.
  let pr (i : ι) : Hom D (D.subrepresentation (U i) (fun x ↦ hr x i) (hN i)) :=
    Hom.codRestrict (D' := D) (U i) (fun x ↦ hr x i) (hN i)
      { toLinearMap := hU.diagonalAlgHom (Pi.single i 1)
        isIntertwining' x := ((hU.forall_commute_diagonalAlgHom_iff (D.r x)).2
          (Submodule.mem_familyInvariant.2 fun i ↦ hr x i) _).eq
        comp_N := ((hU.forall_commute_diagonalAlgHom_iff D.N).2
          (Submodule.mem_familyInvariant.2 hN) _).eq }
      (hU.diagonalAlgHom_single_one_mem i)
  have hpr (i : ι) (x : V) : (pr i x : V) = hU.diagonalAlgHom (Pi.single i 1) x :=
    Hom.coe_codRestrict_apply _ _ _ _ _ x
  refine ⟨fun h i ↦ isPure_of_sum_comp_eq_id (ι := Unit) (fun _ ↦ h) (fun _ ↦ pr i)
    (fun _ ↦ Hom.subtype D (U i) (fun x ↦ hr x i) (hN i)) fun x ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · rw [Fintype.sum_unique, hpr, Hom.subtype_apply, hU.diagonalAlgHom_apply_of_mem _ x.property,
      Pi.single_eq_same, one_smul]
  · -- Only finitely many summands are nonzero, and the sum of their projections is the identity.
    have : Finite {i // U i ≠ ⊥} := WellFoundedGT.finite_ne_bot_of_iSupIndep hU.submodule_iSupIndep
    have := Fintype.ofFinite {i // U i ≠ ⊥}
    refine isPure_of_sum_comp_eq_id (fun i : {i // U i ≠ ⊥} ↦ h i)
      (fun i ↦ Hom.subtype D (U i) (fun x ↦ hr x i) (hN i)) (fun i ↦ pr i) fun x ↦ ?_
    simp only [Hom.subtype_apply, hpr]
    induction x using hU.induction with
    | mem j y hy =>
      by_cases hj : U j = ⊥
      · simp [(Submodule.mem_bot E).1 (hj ▸ hy)]
      · simp only [hU.diagonalAlgHom_apply_of_mem _ hy]
        rw [Finset.sum_eq_single (⟨j, hj⟩ : {i // U i ≠ ⊥}) (fun i _ hij ↦ ?_) (by simp),
          Pi.single_eq_same, one_smul]
        rw [Pi.single_eq_of_ne fun hji ↦ hij (Subtype.ext hji.symm), zero_smul]
    | zero => simp
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-! ### Filtrations with pure graded pieces -/

section HasPureGradedPieces

variable [SeparatelyContinuousMul W]

/-- An increasing filtration `Fil` **has pure graded pieces** for a parameter `D` if it is stable
under the Weil action and the monodromy, and the graded piece `Fil i ⧸ Fil (i - 1)` is pure of
weight `i` for every `i`. That `Fil` is increasing is not part of the definition. -/
def HasPureGradedPieces (D : WeilDeligneParameter E W V deg q) (Fil : ℤ → Submodule E V) : Prop :=
  ∃ (hr : ∀ w i, Fil i ≤ (Fil i).comap (D.r w)) (hN : ∀ i, Fil i ≤ (Fil i).comap D.N),
    ∀ i, (D.gradedPiece Fil hr hN i).IsPure i

variable {D : WeilDeligneParameter E W V deg q} {Fil : ℤ → Submodule E V}

/-- For a stable filtration, having pure graded pieces is a condition on the graded pieces only. -/
theorem hasPureGradedPieces_iff (hr : ∀ w i, Fil i ≤ (Fil i).comap (D.r w))
    (hN : ∀ i, Fil i ≤ (Fil i).comap D.N) :
    D.HasPureGradedPieces Fil ↔ ∀ i, (D.gradedPiece Fil hr hN i).IsPure i :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hr, hN, h⟩⟩

/-- A filtration with pure graded pieces is stable under the Weil action. -/
theorem HasPureGradedPieces.le_comap_r (h : D.HasPureGradedPieces Fil) (x : W) (i : ℤ) :
    Fil i ≤ (Fil i).comap (D.r x) :=
  h.choose x i

/-- A filtration with pure graded pieces is stable under the monodromy. -/
theorem HasPureGradedPieces.le_comap_N (h : D.HasPureGradedPieces Fil) (i : ℤ) :
    Fil i ≤ (Fil i).comap D.N :=
  h.choose_spec.choose i

/-- The graded piece of degree `i` of a filtration with pure graded pieces is pure of weight `i`. -/
theorem HasPureGradedPieces.isPure_gradedPiece (h : D.HasPureGradedPieces Fil) (i : ℤ) :
    (D.gradedPiece Fil h.le_comap_r h.le_comap_N i).IsPure i :=
  h.choose_spec.choose_spec i

/-- An isomorphism of parameters carries a filtration with pure graded pieces to one with pure
graded pieces. -/
theorem HasPureGradedPieces.of_iso (h : D.HasPureGradedPieces Fil)
    {D' : WeilDeligneParameter E W V' deg q} (f : Iso D D') {Fil' : ℤ → Submodule E V'}
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) :
    D'.HasPureGradedPieces Fil' := by
  refine (hasPureGradedPieces_iff (fun w i ↦ ?_) fun i ↦ ?_).2 fun i ↦
    (f.gradedPieceCongr hf i).isPure_iff.1 (h.isPure_gradedPiece i)
  · rw [← hf, ← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← f.comp_r, Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (h.le_comap_r w i))
  · rw [← hf, ← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← f.comp_N, Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (h.le_comap_N i))

/-- **Having pure graded pieces is invariant under isomorphism**, if the isomorphism carries one
filtration to the other. -/
theorem Iso.hasPureGradedPieces_iff {D' : WeilDeligneParameter E W V' deg q} (f : Iso D D')
    {Fil' : ℤ → Submodule E V'} (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) :
    D.HasPureGradedPieces Fil ↔ D'.HasPureGradedPieces Fil' :=
  ⟨fun h ↦ h.of_iso f hf, fun h ↦ h.of_iso f.symm fun i ↦ by
    rw [Iso.symm_toLinearEquiv]; exact (Submodule.map_symm_eq_iff _).2 (hf i)⟩

/-- A geometric Frobenius lift is mixed on a parameter that has a finite filtration with pure graded
pieces. -/
theorem HasPureGradedPieces.isMixed (h : D.HasPureGradedPieces Fil) (hFil : Monotone Fil) {a b : ℤ}
    (ha : Fil a = ⊥) (hb : Fil b = ⊤) {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    IsMixed q (D.r Φ) :=
  (isMixed_iff_forall_isMixed_gradedPiece_map hFil (h.le_comap_r Φ) ha hb).2 fun i ↦ by
    rw [← gradedPiece_r_apply D Fil h.le_comap_r h.le_comap_N i]
    exact ((h.isPure_gradedPiece i).isGradedPure hΦ).isMixed_of_isMonodromyFiltration
      (Module.End.isMonodromyFiltration_zero_monodromyFiltration
        (D.gradedPiece Fil h.le_comap_r h.le_comap_N i).isNilpotent_N)

/-- If the monodromy of every graded piece of a filtration with pure graded pieces is zero, then a
geometric Frobenius lift is itself pure of weight `i` on the graded piece of degree `i`. -/
theorem HasPureGradedPieces.isGradedPure_of_forall_N_eq_zero (h : D.HasPureGradedPieces Fil)
    (hN₀ : ∀ i, (D.gradedPiece Fil h.le_comap_r h.le_comap_N i).N = 0) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) : IsGradedPure q 0 Fil (D.r Φ) where
  le_comap := h.le_comap_r Φ
  isPure i := by
    rw [zero_add, ← gradedPiece_r_apply D Fil h.le_comap_r h.le_comap_N i Φ]
    exact (isPure_iff_of_N_eq_zero (hN₀ i)).1 (h.isPure_gradedPiece i) Φ hΦ

end HasPureGradedPieces

/-! ### The special parameters -/

section Special

variable {n : ℕ}

variable (E) in
omit [Algebra ℚ E] in
/-- The grading of `Eⁿ = Fin n → E` by the weights of `Sp(n)` at a geometric Frobenius lift: the
standard basis vector `eᵢ` has weight `-2 i`, so the piece of weight `k` consists of the vectors
supported on the coordinates `i` with `-2 i = k`. -/
private noncomputable def specialGrading (n : ℕ) (k : ℤ) : Submodule E (Fin n → E) :=
  Pi.spanSubset E {i : Fin n | -2 * (i : ℤ) = k}

omit [Algebra ℚ E] in
private theorem mem_specialGrading {k : ℤ} {x : Fin n → E} :
    x ∈ specialGrading E n k ↔ ∀ i : Fin n, x i ≠ 0 → -2 * (i : ℤ) = k :=
  Pi.mem_spanSubset_iff.trans (forall_congr' fun _ ↦ not_imp_comm)

omit [Algebra ℚ E] in
/-- The monodromy filtration of the shift on `Eⁿ`, read off from its Jordan-chain basis: in degree
`a` it is spanned by the `eᵢ` with `n - 1 - 2 i ≤ a`, that is by the pieces of weight at most
`1 - n + a`. -/
private theorem monodromyFiltration_finShift (hn : 0 < n) (a : ℤ) :
    (finShift E n).monodromyFiltration a = ⨆ k ≤ 1 - (n : ℤ) + a, specialGrading E n k := by
  let b := (Pi.basisFun E (Fin n)).reindex (Equiv.uniqueSigma fun _ : Unit ↦ Fin n).symm
  have hb (p : Σ _ : Unit, Fin n) : b p = Pi.single p.2 1 := by
    simp [b, Basis.reindex_apply, Equiv.uniqueSigma_apply]
  have hspan : (finShift E n).monodromyFiltration a =
      Submodule.span E (b '' {p | (n : ℤ) - 1 - 2 * (p.2 : ℕ) ≤ a}) := by
    rw [finShift_eq_chainShift, (b.jordanChainBasis fun _ ↦ hn).monodromyFiltration_eq_span,
      Basis.basis_jordanChainBasis]
    -- The chains of `Basis.jordanChainBasis` have length `n` by definition.
    rfl
  rw [hspan]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun k hk x hx ↦ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    refine Submodule.mem_iSup_of_mem (-2 * (p.2 : ℤ)) (Submodule.mem_iSup_of_mem
      (by simp only [Set.mem_ofPred_eq] at hp; omega) (mem_specialGrading.2 fun j hj ↦ ?_))
    rw [hb, Pi.single_apply] at hj
    split_ifs at hj with h
    · rw [h]
    · exact absurd rfl hj
  · rw [Basis.mem_span_image]
    rintro p hp
    have := mem_specialGrading.1 hx p.2 (by simpa [b, Equiv.uniqueSigma_apply] using hp)
    simp only [Set.mem_ofPred_eq]
    omega

/-- For `q ≥ 2`, the special parameter `Sp(n)` is pure of weight `1 - n`: at a geometric
Frobenius lift the basis vector `eᵢ` has weight `-2 i` and spans the graded piece of degree
`n - 1 - 2 i` of the monodromy filtration. In particular `Sp(2)` is pure of weight `-1`, although
its Frobenius weights `0` and `-2` differ. -/
theorem isPure_special (hdeg : Continuous deg) (hq : (q : E) ≠ 0) (hq₁ : 1 < q) (n : ℕ) :
    (special q n hdeg hq).IsPure (1 - n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isPure_of_subsingleton _
  intro Φ hΦ
  rw [special_N, funext (monodromyFiltration_finShift hn)]
  have hφ (k : ℤ) :
      specialGrading E n k ≤ (specialGrading E n k).comap ((special q n hdeg hq).r Φ) :=
    fun x hx ↦ mem_specialGrading.2 fun i hi ↦ mem_specialGrading.1 hx i fun h ↦ by
      simp [h] at hi
  refine isGradedPure_biSup_le hφ fun k ↦ ?_
  -- On the piece of weight `k`, the Frobenius lift is multiplication by `q ^ (k / 2)`.
  have hrestrict : ((special q n hdeg hq).r Φ).restrict (hφ k) =
      ((q : E) ^ (k / 2)) • (1 : Module.End E (specialGrading E n k)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ ?_)
    simp only [LinearMap.restrict_apply, special_r_apply, hΦ, toAdd_ofAdd, LinearMap.smul_apply,
      one_apply_eq_self, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hxi : (x : Fin n → E) i = 0
    · simp [hxi]
    · have := mem_specialGrading.1 x.property i hxi
      rw [show k / 2 = -1 * (i : ℤ) by omega]
  rw [hrestrict]
  rcases Int.even_or_odd k with ⟨l, rfl⟩ | hodd
  · apply isPure_smul_one
    have := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq₁) l
    rw [show l + l = 2 * l by ring, show 2 * l / 2 = l by omega]
    simpa using this
  · -- In odd weight the piece is zero.
    have : Subsingleton (specialGrading E n k) := by
      refine ⟨fun x y ↦ Subtype.ext (funext fun i ↦ ?_)⟩
      have hx := mem_specialGrading.1 x.property i
      have hy := mem_specialGrading.1 y.property i
      obtain ⟨m, rfl⟩ := hodd
      rw [show (x : Fin n → E) i = 0 by by_contra h; have := hx h; omega,
        show (y : Fin n → E) i = 0 by by_contra h; have := hy h; omega]
    exact TauCeti.isPure_of_subsingleton

end Special

end TauCeti.WeilDeligneParameter
