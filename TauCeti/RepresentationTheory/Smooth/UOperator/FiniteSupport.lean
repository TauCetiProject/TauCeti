/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.UOperator.UniformSupport
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RingTheory.Semisimple.Burnside
import TauCeti.Topology.Algebra.Group.DoubleCoset

/-!
# Finitely many irreducible representations with a common support

Let `K` be a compact subgroup of a topological group `G`, of pro-order invertible in the field `k`,
and let `U_g = e_K ∘ ρ(g)` be the operators on the invariants `V^K` of a smooth representation `ρ`
(`Representation.invariantsUOperator`). They carry the matrix coefficients of `ρ` at level `K`:
`U_g = 0` if and only if the coefficients of all `K`-invariant linear forms and vectors vanish at
`g` (`Representation.invariantsUOperator_eq_zero_iff_forall_dual`).

Let `V_i` be pairwise non-isomorphic irreducible smooth representations on which a subgroup `Z` acts
through the same scalars, for instance a central subgroup acting through one character, or the
trivial subgroup. Suppose that for all `i` the operators `U_g` on `V_i^K` vanish for `g` outside one
set `Ω`, which meets only finitely many, say `n`, of the double cosets `K g (K Z)`. Then
`∑ i, dim V_i^K ≤ n`, and `∑ i, (dim V_i^K) ^ 2 ≤ n` if `k` is algebraically closed. So the
representations with `V_i^K ≠ 0` are finite in number, and their invariants are finite-dimensional.

For the proof, let `a = ∑ g, a_g g` be an element of the group algebra. For `v ∈ V_i^K` the average
`e_K (a v)` is `∑ g, a_g U_g v`. By Jacobson density, applied to the simple modules `V_i` over the
group algebra (`IsSemisimpleModule.exists_forall_mem_smul_eq`), there are enough elements `a` to
carry nonzero vectors `v_i ∈ V_i^K` to arbitrary vectors of the `V_i^K`. Hence the families
`(U_g v_i)_i` span `∏ i, V_i^K`. Up to scalars there are at most `n` nonzero ones among them.
If `k` is algebraically closed, then the families `(U_g)_i` even span `∏ i, End_k(V_i^K)`.

If the `V_i` are compact representations, a common compact support also exists whenever they are
finite in number. In this way finiteness is equivalent to a uniform bound for the support. For the
cuspidal representations of a reductive group over a nonarchimedean local field, such a bound
follows from a uniform bound for the dimensions `dim V_i^K`, by
`Representation.invariantsUOperator_eq_zero_of_notMem_of_rank_le`. The combination is
`Representation.finite_of_forall_rank_invariants_le`, for an abstract group with a decomposition of
the shape of the Cartan decomposition.

## Main results

* `Representation.IsIrreducible.finiteDimensional_invariants_of_invariantsUOperator_eq_zero`: the
  invariants of one irreducible representation are finite-dimensional if the operators `U_g` have
  finite support modulo `K` and a subgroup acting by scalars.
* `Representation.sum_finrank_invariants_le_ncard`,
  `Representation.sum_finrank_invariants_sq_le_ncard`: the bounds for the sum of the dimensions and
  of their squares.
* `Representation.finite_of_isCompact_of_forall_invariantsUOperator_eq_zero`: finiteness for a
  common support that is compact modulo `Z`.
* `Representation.finite_iff_exists_isCompact_forall_invariantsUOperator_eq_zero`: for compact
  irreducible representations, finiteness is equivalent to a common compact support.
* `Representation.finite_of_forall_rank_invariants_le`: finiteness from a uniform bound for the
  dimensions of the invariants, if the coinvariants under contracted subgroups vanish.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.4, Proposition 21, its Corollary and Lemma 18, and §2.2,
  Theorem 16 and its Corollary.
-/

public section

open Filter Module
open scoped MonoidAlgebra Pointwise

namespace Representation

section Family

variable {k G : Type*} [Field k] [Group G] {K Z : Subgroup G} {Ω : Set G}
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ρ : ∀ i, Representation k G (V i)}

/-- If a subgroup `Z` acts on all the `ρ i` by common scalars, then so does `K ⊔ Z` on the
`K`-invariants. -/
private theorem exists_forall_apply_eq_smul
    (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v, ρ i z v = a • v) {x : G} (hx : x ∈ K ⊔ Z) :
    ∃ a : k, ∀ i, ∀ v ∈ invariants ((ρ i).comp K.subtype), ρ i x v = a • v := by
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨1, fun i v hv ↦ by simpa using hv ⟨x, hx⟩⟩
    · exact (hZ x hx).imp fun a ha i v _ ↦ ha i v
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨b * a, fun i v hv ↦ by
      rw [map_mul, mul_apply_eq_comp, hb i v hv, map_smul, ha i v hv, smul_smul]⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a⁻¹, fun i v hv ↦ ?_⟩
    have h : v = a • ρ i x⁻¹ v := by
      rw [← map_smul, ← ha i v hv, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self]
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_smul] at h; simp [h]
    · conv_rhs => rw [h, inv_smul_smul₀ ha0]

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K]
  (hK : TauCeti.HasUnitProOrder k K) [∀ i, IsSmooth (ρ i)]

variable (ρ) in
/-- The span of the families `(U_g)_i` in `∏ i, End_k(V_i^K)`. -/
private noncomputable def uOperatorSpan :
    Submodule k (∀ i, Module.End k (invariants ((ρ i).comp K.subtype))) :=
  Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g)

/-- **The support bounds the dimension of the span of the operators `U_g`**: the span is generated
by one operator for each double coset `K g (K ⊔ Z)` that meets `Ω`. -/
private theorem finrank_uOperatorSpan_le
    (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v, ρ i z v = a • v)
    (hΩ : (DoubleCoset.mk K (K ⊔ Z) '' Ω).Finite)
    (h : ∀ i, ∀ g ∉ Ω, (ρ i).invariantsUOperator K hK g = 0) :
    FiniteDimensional k (uOperatorSpan ρ hK) ∧
      finrank k (uOperatorSpan ρ hK) ≤ (DoubleCoset.mk K (K ⊔ Z) '' Ω).ncard := by
  let u (g : G) (i : ι) := (ρ i).invariantsUOperator K hK g
  let r (d : DoubleCoset.mk K (K ⊔ Z) '' Ω) := u (Quotient.out d.val)
  have := hΩ.fintype
  have hle : uOperatorSpan ρ hK ≤ Submodule.span k (Set.range r) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    by_cases hg : g ∈ Ω
    · -- `g` and the representative of its double coset differ by scalars on the invariants
      obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mk_out_eq_mul K (K ⊔ Z) g
      obtain ⟨a, ha⟩ := exists_forall_apply_eq_smul hZ (inv_mem hy)
      have hgxy : g = x⁻¹ * (Quotient.out (DoubleCoset.mk K (K ⊔ Z) g) * y⁻¹) := by
        rw [hxy]; group
      have hu : u g = a • r ⟨_, g, hg, rfl⟩ := by
        refine funext fun i ↦ LinearMap.ext fun v ↦ Subtype.ext ?_
        rw [Pi.smul_apply, LinearMap.smul_apply, SetLike.val_smul, coe_invariantsUOperator_apply,
          coe_invariantsUOperator_apply]
        conv_lhs => rw [hgxy, uOperator_mul_left_of_mem _ _ _ (inv_mem hx),
          uOperator_mul_right_apply, ha i v v.property, map_smul]
      exact (congrArg (· ∈ _) hu).mpr (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · have hu : u g = 0 := funext fun i ↦ h i g hg
      exact (congrArg (· ∈ _) hu).mpr (zero_mem _)
  have := FiniteDimensional.span_of_finite k (Set.finite_range r)
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact finrank_range_le_card r

/-- For `a` in the group algebra, the operators `v ↦ e_K (a v)` on the `V_i^K` are a linear
combination of the operators `U_g`. -/
private theorem exists_mem_uOperatorSpan (a : k[G]) :
    ∃ e ∈ uOperatorSpan ρ hK, ∀ i, ∀ v : invariants ((ρ i).comp K.subtype),
      (e i v : V i) = smoothAverage ((ρ i).comp K.subtype) hK ((ρ i).asAlgebraHom a v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b ha hb =>
    obtain ⟨e, he, h⟩ := ha
    obtain ⟨e', he', h'⟩ := hb
    exact ⟨e + e', add_mem he he', fun i v ↦ by simp [h, h']⟩
  | single g c =>
    exact ⟨_, Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩), fun i v ↦ by
      simp [uOperator_apply]⟩

/-- Non-isomorphic representations are non-isomorphic modules over the group algebra. -/
private theorem pairwise_isEmpty_asModule_linearEquiv {k G ι : Type*} [Field k] [Group G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {ρ : ∀ i, Representation k G (V i)} (hne : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    Pairwise fun i j ↦ IsEmpty ((ρ i).asModule ≃ₗ[k[G]] (ρ j).asModule) := fun _ _ hij ↦
  ⟨fun e ↦ (hne hij).false (TauCeti.Representation.equivOfAsModuleLinearEquiv e)⟩

variable [∀ i, (ρ i).IsIrreducible] (hne : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))

include hne in
/-- For suitable vectors `v_i ∈ V_i^K`, the families `(U_g v_i)_i` span `∏ i, V_i^K`. -/
private theorem exists_forall_exists_mem_uOperatorSpan_apply_eq [Finite ι] :
    ∃ v : ∀ i, invariants ((ρ i).comp K.subtype), ∀ w : ∀ i, invariants ((ρ i).comp K.subtype),
      ∃ e ∈ uOperatorSpan ρ hK, ∀ i, e i (v i) = w i := by
  have hv (i : ι) : ∃ v : invariants ((ρ i).comp K.subtype),
      ∀ w : invariants ((ρ i).comp K.subtype), ∃ r : k[G],
        r • (ρ i).asModuleEquiv.symm v = (ρ i).asModuleEquiv.symm w := by
    rcases subsingleton_or_nontrivial (invariants ((ρ i).comp K.subtype)) with _ | _
    · exact ⟨0, fun w ↦ ⟨0, by
        rw [zero_smul, Subsingleton.elim w 0, ZeroMemClass.coe_zero, map_zero]⟩⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : invariants ((ρ i).comp K.subtype))
      exact ⟨v, fun w ↦ IsSimpleModule.toSpanSingleton_surjective k[G]
        ((ρ i).asModuleEquiv.symm.map_ne_zero_iff.2 fun h ↦ hv (Subtype.ext h)) _⟩
  choose v r hr using hv
  refine ⟨v, fun w ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_mem_smul_eq
    (pairwise_isEmpty_asModule_linearEquiv hne) (fun i ↦ Module.toModuleEnd
      (Module.End k[G] (ρ i).asModule) (ρ i).asModule (r i (w i)))
    fun i ↦ {(ρ i).asModuleEquiv.symm (v i)}
  obtain ⟨e, he, h⟩ := exists_mem_uOperatorSpan (ρ := ρ) hK a
  refine ⟨e, he, fun i ↦ Subtype.ext ?_⟩
  have hai := congrArg (ρ i).asModuleEquiv
    ((ha i _ (Finset.mem_singleton_self _)).trans (hr i (w i)))
  rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hai
  rw [h, hai, smoothAverage_apply_of_mem_invariants _ hK (w i).property]

include hK in
/-- Over an algebraically closed field, an endomorphism of the finite-dimensional space `V^K` of an
irreducible representation extends to an endomorphism of `V` that commutes with `End_{k[G]}(V)`. -/
private theorem exists_end_asModule_eq {V : Type*} [AddCommGroup V] [Module k V] [IsAlgClosed k]
    (ρ : Representation k G V) [IsSmooth ρ] [ρ.IsIrreducible]
    [FiniteDimensional k (invariants (ρ.comp K.subtype))]
    (φ : Module.End k (invariants (ρ.comp K.subtype))) :
    ∃ f : Module.End (Module.End k[G] ρ.asModule) ρ.asModule,
      ∀ v : invariants (ρ.comp K.subtype),
        f (ρ.asModuleEquiv.symm v) = ρ.asModuleEquiv.symm (φ v) := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp K.subtype)) with _ | _
  · exact ⟨0, fun v ↦ by rw [Subsingleton.elim v 0, map_zero, ZeroMemClass.coe_zero, map_zero,
      map_zero]⟩
  let p := (smoothAverage (ρ.comp K.subtype) hK).codRestrict _
    (smoothAverage_apply_mem_invariants _ hK)
  let L : Module.End k ρ.asModule := ρ.asModuleEquiv.symm.toLinearMap ∘ₗ
    Submodule.subtype _ ∘ₗ φ ∘ₗ p ∘ₗ ρ.asModuleEquiv.toLinearMap
  -- By Schur's lemma, `End_{k[G]}(V)` consists of scalars.
  have hS := IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants
    (ρ := ρ) K.subtype
  refine ⟨{ toFun := L, map_add' := map_add L, map_smul' ψ x := ?_ }, fun v ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hS.surjective ((IntertwiningMap.equivAlgEnd (ρ := ρ)).symm ψ)
    have hψ : ψ = algebraMap k (Module.End k[G] ρ.asModule) c := by
      rw [← AlgEquiv.commutes (IntertwiningMap.equivAlgEnd (ρ := ρ)), hc, AlgEquiv.apply_symm_apply]
    simp [hψ]
  · have hp : p v = v := Subtype.ext (smoothAverage_apply_of_mem_invariants _ hK v.property)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, L, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hp, Submodule.subtype_apply]

include hne in
/-- Over an algebraically closed field, the families `(U_g)_i` span `∏ i, End_k(V_i^K)`. -/
private theorem uOperatorSpan_eq_top [IsAlgClosed k] [Finite ι]
    [∀ i, FiniteDimensional k (invariants ((ρ i).comp K.subtype))] : uOperatorSpan ρ hK = ⊤ := by
  classical
  refine eq_top_iff.2 fun φ _ ↦ ?_
  choose f hf using fun i ↦ exists_end_asModule_eq hK (ρ i) (φ i)
  let b (i : ι) := finBasis k (invariants ((ρ i).comp K.subtype))
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_mem_smul_eq
    (pairwise_isEmpty_asModule_linearEquiv hne) f
    fun i ↦ Finset.univ.image fun j ↦ (ρ i).asModuleEquiv.symm (b i j)
  obtain ⟨e, he, h⟩ := exists_mem_uOperatorSpan (ρ := ρ) hK a
  suffices e = φ from this ▸ he
  refine funext fun i ↦ (b i).ext fun j ↦ Subtype.ext ?_
  have hai := congrArg (ρ i).asModuleEquiv
    ((ha i _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans (hf i (b i j)))
  rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hai
  rw [h, hai, smoothAverage_apply_of_mem_invariants _ hK (φ i (b i j)).property]

include hne in
/-- The space `∏ i, V_i^K` is a quotient of the span of the operators `U_g`. -/
private theorem finrank_pi_invariants_le [Finite ι] [FiniteDimensional k (uOperatorSpan ρ hK)] :
    FiniteDimensional k (∀ i, invariants ((ρ i).comp K.subtype)) ∧
      finrank k (∀ i, invariants ((ρ i).comp K.subtype)) ≤ finrank k (uOperatorSpan ρ hK) := by
  obtain ⟨v, hv⟩ := exists_forall_exists_mem_uOperatorSpan_apply_eq hK hne
  let ev : uOperatorSpan ρ hK →ₗ[k] ∀ i, invariants ((ρ i).comp K.subtype) :=
    LinearMap.pi (fun i ↦ LinearMap.applyₗ (v i) ∘ₗ LinearMap.proj i) ∘ₗ Submodule.subtype _
  have hev : Function.Surjective ev := fun w ↦
    let ⟨e, he, h⟩ := hv w
    ⟨⟨e, he⟩, funext h⟩
  exact ⟨Module.Finite.of_surjective ev hev, ev.finrank_le_finrank_of_surjective hev⟩

/-- **Finite support makes the invariants of an irreducible representation finite-dimensional.** Let
`Z` act by scalars on an irreducible smooth representation `V`. If `U_g = e_K ∘ ρ(g)` vanishes on
`V^K` for `g` outside a set that meets only finitely many double cosets `K g (K Z)`, then `V^K` is
finite-dimensional. -/
theorem IsIrreducible.finiteDimensional_invariants_of_invariantsUOperator_eq_zero
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} [IsSmooth ρ]
    (hρ : ρ.IsIrreducible) (hZ : ∀ z ∈ Z, ∃ a : k, ∀ v, ρ z v = a • v)
    (hΩ : (DoubleCoset.mk K (K ⊔ Z) '' Ω).Finite)
    (h : ∀ g ∉ Ω, ρ.invariantsUOperator K hK g = 0) :
    FiniteDimensional k (invariants (ρ.comp K.subtype)) := by
  have := (finrank_uOperatorSpan_le (ρ := fun _ : Unit ↦ ρ) hK (by simpa using hZ) hΩ
    fun _ ↦ h).1
  have := (finrank_pi_invariants_le (ρ := fun _ : Unit ↦ ρ) hK fun _ _ h ↦ (h rfl).elim).1
  exact .of_surjective (LinearMap.proj (R := k) (φ := fun _ : Unit ↦ invariants (ρ.comp K.subtype))
    ()) (LinearMap.proj_surjective ())

section Bounds

variable (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v, ρ i z v = a • v)
  (hΩ : (DoubleCoset.mk K (K ⊔ Z) '' Ω).Finite)
  (h : ∀ i, ∀ g ∉ Ω, (ρ i).invariantsUOperator K hK g = 0)

include hZ hΩ h

/-- The invariants of each member of a family with common finite support are finite-dimensional. -/
private theorem finiteDimensional_invariants_of_forall (i : ι) :
    FiniteDimensional k (invariants ((ρ i).comp K.subtype)) :=
  IsIrreducible.finiteDimensional_invariants_of_invariantsUOperator_eq_zero hK (ρ := ρ i)
    inferInstance (fun z hz ↦ (hZ z hz).imp fun _ ha ↦ ha i) hΩ (h i)

include hne

/-- **The support bounds the sum of the dimensions of the invariants.** Let `V_i` be finitely many
pairwise non-isomorphic irreducible smooth representations on which `Z` acts through the same
scalars. If `U_g = e_K ∘ ρ_i(g)` vanishes on every `V_i^K` for `g ∉ Ω`, then `∑ i, dim V_i^K` is at
most the number of double cosets `K g (K Z)` that meet `Ω`. -/
theorem sum_finrank_invariants_le_ncard [Fintype ι] :
    ∑ i, finrank k (invariants ((ρ i).comp K.subtype)) ≤
      (DoubleCoset.mk K (K ⊔ Z) '' Ω).ncard := by
  obtain ⟨_, hle⟩ := finrank_uOperatorSpan_le hK hZ hΩ h
  have := finiteDimensional_invariants_of_forall hK hZ hΩ h
  rw [← finrank_pi_fintype]
  exact (finrank_pi_invariants_le hK hne).2.trans hle

/-- **The support bounds the sum of the squares of the dimensions of the invariants**, over an
algebraically closed field: under the hypotheses of
`Representation.sum_finrank_invariants_le_ncard`, `∑ i, (dim V_i^K) ^ 2` is at most the number of
double cosets `K g (K Z)` that meet `Ω`. -/
theorem sum_finrank_invariants_sq_le_ncard [IsAlgClosed k] [Fintype ι] :
    ∑ i, finrank k (invariants ((ρ i).comp K.subtype)) ^ 2 ≤
      (DoubleCoset.mk K (K ⊔ Z) '' Ω).ncard := by
  have := finiteDimensional_invariants_of_forall hK hZ hΩ h
  refine le_trans (le_of_eq ?_) (finrank_uOperatorSpan_le hK hZ hΩ h).2
  rw [uOperatorSpan_eq_top hK hne, finrank_top, finrank_pi_fintype]
  simp_rw [finrank_linearMap, sq]

variable [∀ i, Nontrivial (invariants ((ρ i).comp K.subtype))]

/-- Any finite set of the representations has at most as many elements as there are double cosets
`K g (K Z)` that meet `Ω`, since each contributes at least `1` to the sum of the dimensions. -/
private theorem card_le_ncard (s : Finset ι) :
    s.card ≤ (DoubleCoset.mk K (K ⊔ Z) '' Ω).ncard := by
  have := finiteDimensional_invariants_of_forall hK hZ hΩ h
  refine le_trans ?_ (sum_finrank_invariants_le_ncard (ρ := fun i : s ↦ ρ i) hK
    (hne.comp_of_injective Subtype.val_injective)
    (fun z hz ↦ (hZ z hz).imp fun _ ha i ↦ ha i) hΩ fun i ↦ h i)
  rw [← Fintype.card_coe, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ ↦ finrank_pos

/-- **Finitely many irreducible representations with a common finite support.** Pairwise
non-isomorphic irreducible smooth representations `V_i` with `V_i^K ≠ 0`, on which `Z` acts through
the same scalars, are finite in number if the operators `U_g = e_K ∘ ρ_i(g)` on the `V_i^K` vanish
for `g` outside one set that meets only finitely many double cosets `K g (K Z)`. -/
theorem finite_of_forall_invariantsUOperator_eq_zero : Finite ι := by
  by_contra hinf
  have := not_finite_iff_infinite.1 hinf
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (_ + 1)
  exact absurd (hs ▸ card_le_ncard hK hne hZ hΩ h s) (Nat.not_succ_le_self _)

/-- Under the hypotheses of `Representation.finite_of_forall_invariantsUOperator_eq_zero`, the
number of representations is at most the number of double cosets `K g (K Z)` that meet `Ω`. -/
theorem natCard_le_ncard_of_forall_invariantsUOperator_eq_zero :
    Nat.card ι ≤ (DoubleCoset.mk K (K ⊔ Z) '' Ω).ncard := by
  have := finite_of_forall_invariantsUOperator_eq_zero hK hne hZ hΩ h
  have := Fintype.ofFinite ι
  simpa [Nat.card_eq_fintype_card] using card_le_ncard hK hne hZ hΩ h Finset.univ

end Bounds

include hne in
/-- **Finitely many irreducible representations with a common compact support.** Let `K` be open.
Pairwise non-isomorphic irreducible smooth representations `V_i` with `V_i^K ≠ 0`, on which `Z` acts
through the same scalars, are finite in number if the operators `U_g = e_K ∘ ρ_i(g)` on the `V_i^K`
vanish for `g ∉ C Z`, for one compact set `C`. -/
theorem finite_of_isCompact_of_forall_invariantsUOperator_eq_zero
    [∀ i, Nontrivial (invariants ((ρ i).comp K.subtype))] (hKo : IsOpen (K : Set G))
    (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v, ρ i z v = a • v) {C : Set G} (hC : IsCompact C)
    (h : ∀ i, ∀ g ∉ C * (Z : Set G), (ρ i).invariantsUOperator K hK g = 0) : Finite ι := by
  refine finite_of_forall_invariantsUOperator_eq_zero hK hne hZ ?_ h
  refine (DoubleCoset.finite_image_mk_mul_of_isCompact hKo (K ⊔ Z) hC).subset ?_
  exact Set.image_mono (Set.mul_subset_mul_left (SetLike.coe_subset_coe.2 le_sup_right))

end Family

section Compact

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G)) (hK : TauCeti.HasUnitProOrder k K)

include hKo

/-- For a finitely generated compact representation, the operators `U_g = e_K ∘ ρ(g)` on `V^K`
vanish outside a compact set. -/
theorem HasCompactMatrixCoefficients.exists_isCompact_forall_invariantsUOperator_eq_zero
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    [HasCompactMatrixCoefficients ρ] [Module.Finite k[G] ρ.asModule] :
    ∃ C : Set G, IsCompact C ∧ ∀ g ∉ C, ρ.invariantsUOperator K hK g = 0 := by
  let K' : OpenSubgroup G := ⟨K, hKo⟩
  have : CompactSpace K' := ‹CompactSpace K›
  have : FiniteDimensional k (invariants (ρ.comp K.subtype)) := finiteDimensional_invariants K' hK
  let b := finBasis k (invariants (ρ.comp K.subtype))
  refine ⟨_, isCompact_iUnion fun i ↦
    (hasCompactSupport_smoothAverage (ρ := ρ) K' hK (b i : V)).isCompact,
    fun g hg ↦ b.ext fun i ↦ Subtype.ext ?_⟩
  rw [coe_invariantsUOperator_apply, uOperator_apply]
  exact image_eq_zero_of_notMem_tsupport
    (f := fun g ↦ smoothAverage (ρ.comp K.subtype) hK (ρ g (b i)))
    fun h ↦ hg (Set.mem_iUnion.2 ⟨i, h⟩)

/-- **Finiteness is equivalent to a common compact support.** Let `V_i` be pairwise non-isomorphic
irreducible compact representations with `V_i^K ≠ 0`. They are finite in number if and only if there
is one compact set outside which the operators `U_g = e_K ∘ ρ_i(g)` on all the `V_i^K` vanish. -/
theorem finite_iff_exists_isCompact_forall_invariantsUOperator_eq_zero {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {ρ : ∀ i, Representation k G (V i)}
    [∀ i, HasCompactMatrixCoefficients (ρ i)] [∀ i, (ρ i).IsIrreducible]
    [∀ i, Nontrivial (invariants ((ρ i).comp K.subtype))]
    (hne : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    Finite ι ↔ ∃ C : Set G, IsCompact C ∧
      ∀ i, ∀ g ∉ C, (ρ i).invariantsUOperator K hK g = 0 := by
  refine ⟨fun _ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ?_⟩
  · choose C hC h using fun i ↦
      HasCompactMatrixCoefficients.exists_isCompact_forall_invariantsUOperator_eq_zero hKo hK
        (ρ := ρ i)
    exact ⟨_, isCompact_iUnion hC, fun i g hg ↦ h i g fun hi ↦ hg (Set.mem_iUnion.2 ⟨i, hi⟩)⟩
  · refine finite_of_isCompact_of_forall_invariantsUOperator_eq_zero (Z := ⊥) hK hne hKo ?_ hC ?_
    · exact fun z hz ↦ ⟨1, fun i v ↦ by simp [Subgroup.mem_bot.1 hz]⟩
    · simpa using h

end Compact

section Uniform

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {K : Subgroup G}
  {K₀ D R : Set G}

/-- If `K₀` and `R` normalise the open subgroup `K`, then a product `K₀ D S R` meets only finitely
many double cosets `K g K` if `K₀`, `D` and `R` are compact and `S` is finite. Joint continuity of
the multiplication, which would make the product compact, is not needed. -/
private theorem finite_image_mk_mul_mul_mul (hKo : IsOpen (K : Set G))
    (hK₀ : K₀ ⊆ Subgroup.normalizer (K : Set G)) (hR : R ⊆ Subgroup.normalizer (K : Set G))
    (hK₀c : IsCompact K₀) (hDc : IsCompact D) (hRc : IsCompact R) {S : Set G} (hS : S.Finite)
    (L : Subgroup G) (hL : K ≤ L) :
    (DoubleCoset.mk K L '' (K₀ * D * S * R * (L : Set G))).Finite := by
  obtain ⟨F₁, hF₁, hF₁f, hcov₁⟩ := hK₀c.exists_finite_subset_subgroup_mul hKo
  obtain ⟨F₂, -, hF₂f, hcov₂⟩ := hDc.exists_finite_subset_subgroup_mul hKo
  obtain ⟨F₃, hF₃, hF₃f, hcov₃⟩ := hRc.exists_finite_subset_subgroup_mul hKo
  refine ((((hF₁f.mul hF₂f).mul hS).mul hF₃f).image (DoubleCoset.mk K L)).subset ?_
  rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, hx, d, hd, rfl⟩, s, hs, rfl⟩, y, hy, rfl⟩, l, hl, rfl⟩, rfl⟩
  obtain ⟨k₁, hk₁, f₁, hf₁, rfl⟩ := hcov₁ hx
  obtain ⟨k₂, hk₂, f₂, hf₂, rfl⟩ := hcov₂ hd
  obtain ⟨k₃, hk₃, f₃, hf₃, rfl⟩ := hcov₃ hy
  -- move `k₂` to the left past `f₁`, and `k₃` to the right past `f₃`
  have h₂ : f₁ * k₂ * f₁⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.1 (hK₀ (hF₁ hf₁)) k₂).1 hk₂
  have h₃ : f₃⁻¹ * k₃ * f₃ ∈ K := (Subgroup.mem_normalizer_iff''.1 (hR (hF₃ hf₃)) k₃).1 hk₃
  refine ⟨f₁ * f₂ * s * f₃, Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hf₁ hf₂) hs) hf₃,
    DoubleCoset.eq.2 ⟨k₁ * (f₁ * k₂ * f₁⁻¹), mul_mem hk₁ h₂, f₃⁻¹ * k₃ * f₃ * l,
      mul_mem (hL h₃) hl, ?_⟩⟩
  group

/-- **Finiteness from a uniform bound for the invariants.** Let the group `G = K₀ D s(Λ) R Z` be a
product, where `K₀`, `D` and `R` are compact sets, `K₀` and `R` normalise the compact open subgroup
`K`, the commutative monoid `Λ` is generated by finitely many elements `t j`, and `D` and `s(Λ)` lie
in a submonoid `T` along all pairs of elements of which `K` splits. For each `j` let `N j` be a
subgroup of `G` that the powers of `s (t j)` contract into `K`.

Let `V_i` be pairwise non-isomorphic irreducible smooth representations with `V_i^K ≠ 0`, on which
the subgroup `Z` acts through the same scalars, and such that `V_i^K` is contained in the span
`V_i(N j)` of the vectors `n v - v` with `n ∈ N j`, for instance because the coinvariants under all
the `N j` are zero. If one natural number bounds all the dimensions `dim V_i^K`, then there are only
finitely many `V_i`.

This is the argument for the finiteness of the number of cuspidal representations, at a fixed level
and with a fixed central character, of a reductive group over a nonarchimedean local field; there
the `N j` are unipotent radicals of proper parabolic subgroups. -/
theorem finite_of_forall_rank_invariants_le {k : Type*} [Field k] [CompactSpace K]
    (hKo : IsOpen (K : Set G)) (hK : TauCeti.HasUnitProOrder k K) {Λ κ : Type*} [CommMonoid Λ]
    [Finite κ] {t : κ → Λ} {s : Λ →* G} {T : Submonoid G} {Z : Subgroup G} {N : κ → Subgroup G}
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ K, ∃ a b : G, c = a * b ∧ x * a * x⁻¹ ∈ K ∧ y⁻¹ * b * y ∈ K)
    (hs : ∀ l, s l ∈ T) (hD : D ⊆ T) (ht : Submonoid.closure (Set.range t) = ⊤)
    (hK₀ : K₀ ⊆ Subgroup.normalizer (K : Set G)) (hR : R ⊆ Subgroup.normalizer (K : Set G))
    (hK₀c : IsCompact K₀) (hDc : IsCompact D) (hRc : IsCompact R)
    (hG : K₀ * D * Set.range s * R * (Z : Set G) = Set.univ)
    (hN : ∀ j, ∀ n ∈ N j, ∀ᶠ m : ℕ in atTop, s (t j) ^ m * n * (s (t j) ^ m)⁻¹ ∈ K)
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {ρ : ∀ i, Representation k G (V i)} [∀ i, IsSmooth (ρ i)] [∀ i, (ρ i).IsIrreducible]
    [∀ i, Nontrivial (invariants ((ρ i).comp K.subtype))]
    (hne : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v, ρ i z v = a • v)
    (hV : ∀ i j, invariants ((ρ i).comp K.subtype) ≤ Coinvariants.ker ((ρ i).comp (N j).subtype))
    {c : ℕ} (hc : ∀ i, Module.rank k (invariants ((ρ i).comp K.subtype)) ≤ c) : Finite ι := by
  cases nonempty_fintype κ
  let S : Set G := Set.range fun m : κ → Fin c ↦ s (∏ j, t j ^ (m j : ℕ))
  refine finite_of_forall_invariantsUOperator_eq_zero (Ω := K₀ * D * S * R * (Z : Set G)) hK hne hZ
    ((finite_image_mk_mul_mul_mul hKo hK₀ hR hK₀c hDc hRc (Set.finite_range _) (K ⊔ Z)
      le_sup_left).subset (Set.image_mono (Set.mul_subset_mul_left
        (SetLike.coe_subset_coe.2 le_sup_right)))) fun i g hg ↦ ?_
  obtain ⟨g, hg₀, z, hz, rfl⟩ := hG.ge (Set.mem_univ g)
  obtain ⟨a, ha⟩ := hZ z hz
  have h₀ := (ρ i).invariantsUOperator_eq_zero_of_notMem_of_rank_le hK hT hs hD ht hK₀ hR hN (hc i)
    (hV i) hg₀ fun h ↦ hg (Set.mul_mem_mul h hz)
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  have hv := congrArg Subtype.val (LinearMap.congr_fun h₀ v)
  rw [coe_invariantsUOperator_apply] at hv ⊢
  rw [uOperator_mul_right_apply, ha i, map_smul, hv]
  simp

end Uniform

end Representation
