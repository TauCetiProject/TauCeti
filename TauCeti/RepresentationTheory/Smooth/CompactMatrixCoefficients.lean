/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Averaging.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Stabilizer
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Support
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.LocallyConstant.Compact
import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Smooth representations with compactly supported matrix coefficients

Let `ρ` be a smooth representation of a topological group `G` on `V`. The *matrix coefficient* of a
linear form `l` and a vector `v` is the function `g ↦ l (ρ(g) v)` on `G`
(`Representation.matrixCoefficient`). If `l` is smooth, the support of this function is a union of
cosets of an open subgroup, so replacing `g` by `g⁻¹` does not affect any of the conditions below,
even if the inversion of `G` is not continuous. The representation is *compact*
(`Representation.HasCompactMatrixCoefficients`) when the matrix coefficients of all smooth linear
forms are compactly supported, and *compact modulo the centre*
(`Representation.HasCompactMatrixCoefficientsModCenter`) when the support of every such coefficient
has relatively compact image in `G ⧸ Z(G)`. The second is the condition satisfied by the cuspidal
representations of a reductive `p`-adic group; it is weaker, since every smooth representation of a
commutative group is compact modulo the centre, while a nonzero trivial representation on a
projective module (for instance over a field) is compact only when `G` is compact.

Suppose that `G` has a compact open subgroup whose pro-order is invertible in the coefficient field
`k`; every locally profinite group has one when `k` has characteristic zero. Let `e_K` be the
averaging projector onto the vectors fixed by such a subgroup `K`. Then `ρ` is compact exactly when
all the functions `g ↦ e_K (ρ(g) v)`, for all such `K`, are compactly supported. For a
compact representation each of these functions takes only finitely many values, so its values span a
finite-dimensional space. As `V^K = e_K V`, a finitely generated compact representation is therefore
admissible: the intersections of one such subgroup with compact open subgroups still have invertible
pro-order. Only the results on subrepresentations
(`Representation.HasCompactMatrixCoefficients.of_injective` and its analogue modulo the centre)
assume that the subgroups `K` form a neighbourhood basis of `1`.

## Main definitions

* `Representation.HasCompactMatrixCoefficients`: smooth with compactly supported matrix
  coefficients.
* `Representation.HasCompactMatrixCoefficientsModCenter`: smooth with matrix coefficients supported
  in sets that are relatively compact modulo the centre.
* `Representation.cosetMatrixCoefficient`: for a compact representation and a linear form `l` fixed
  by an open subgroup `K`, the intertwining map `w ↦ ∑ l (ρ(g⁻¹) w) [g K]` to the permutation
  representation on `G ⧸ K`.

## Main results

* `Representation.isLocallyConstant_matrixCoefficient`: matrix coefficients of smooth
  representations are locally constant.
* `Representation.isOpen_stabilizer_support_matrixCoefficient`: the support of the matrix
  coefficient of a smooth linear form is stable under left translation by an open subgroup. So it
  is closed (`Representation.tsupport_matrixCoefficient_eq_support`), and so is its image in the
  coset space of any subgroup (`Representation.isClosed_image_mk_support_matrixCoefficient`).
* `Representation.hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage`: the
  description by the functions `g ↦ e_K (ρ(g) v)`.
* `Representation.HasCompactMatrixCoefficients.hasCompactSupport_coinvariantsMk` and
  `Representation.HasCompactMatrixCoefficients.finite_range_coinvariantsMk`: for every open
  subgroup `K`, the class of `ρ(g) v` in the coinvariants `V_K` is compactly supported and takes
  only finitely many values, as a function of `g`.
* `Representation.HasCompactMatrixCoefficients.finite_range_smoothAverage`: the function
  `g ↦ e_K (ρ(g) v)` takes only finitely many values.
* `Representation.HasCompactMatrixCoefficients.finiteDimensional_span_smoothAverage`: the values of
  `g ↦ e_K (ρ(g) v)` span a finite-dimensional space.
* `Representation.HasCompactMatrixCoefficients.finiteDimensional_invariants`: the vectors of a
  finitely generated compact representation fixed by `K` form a finite-dimensional space.
* `Representation.HasCompactMatrixCoefficients.isAdmissible`: a finitely generated compact
  representation is admissible if some compact open subgroup has invertible pro-order.
* `HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_coinvariantsMk` and
  `HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage`, in the
  namespace `Representation`: if `ρ` is compact modulo the centre, then the classes of `ρ(g) v` in
  `V_K`, for every open subgroup `K`, and the averages `e_K (ρ(g) v)` are supported in sets that
  are relatively compact modulo the centre.
* `HasCompactMatrixCoefficientsModCenter.finiteDimensional_span_smoothAverage_of_scalar`:
  the averaged orbit of a central eigenvector spans a finite-dimensional space.
* `Representation.HasCompactMatrixCoefficientsModCenter.isAdmissible_of_scalar`: under the
  same existence hypothesis, a finitely generated representation compact modulo the centre
  is admissible if the centre acts by scalars.
* `Representation.HasCompactMatrixCoefficientsModCenter.isAdmissible_of_isIrreducible`:
  under the same existence hypothesis, if every open subgroup has countable index and
  the field is uncountable and algebraically closed, every irreducible representation
  compact modulo the centre is admissible.
* `Representation.HasCompactMatrixCoefficients.smoothDual`: the smooth dual of an admissible compact
  representation is compact. More generally
  (`Representation.HasCompactMatrixCoefficients.smoothDual_of_surjective`), so is that of a compact
  representation over a commutative semiring if evaluation into the smooth bidual is surjective.
* `Representation.HasCompactMatrixCoefficients.of_smoothDual` and
  `Representation.hasCompactMatrixCoefficients_smoothDual_iff`: a smooth representation is compact
  if its smooth dual is, and for admissible representations this is an equivalence.
* `Representation.matrixCoefficient_smoothDual_smoothDualEval`: the coefficient of the smooth dual
  at the evaluation at `v` and a smooth linear form `f` is `g ↦ f (ρ(g⁻¹) v)`. Its support is
  compact modulo a normal subgroup exactly when that of the coefficient of `f` and `v` is
  (`Representation.isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff`).
* `Representation.HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual`: an open subgroup
  fixing a nonzero linear form on a compact representation is compact.
* `Representation.eq_cosetMatrixCoefficient_iff`: an intertwining map to the permutation
  representation on `G ⧸ K` is determined by its coefficient at the coset `K`.
* `Representation.HasCompactMatrixCoefficients.of_surjective`: quotients of compact representations
  are compact.
* `Representation.HasCompactMatrixCoefficients.of_injective`: subrepresentations of compact
  representations are compact, over a field in which the compact open subgroups of `G` of
  invertible pro-order form a neighbourhood basis of `1`.
* `Representation.HasCompactMatrixCoefficientsModCenter.of_surjective` and
  `Representation.HasCompactMatrixCoefficientsModCenter.of_injective`: the same for compactness
  modulo the centre.
* `Representation.HasCompactMatrixCoefficientsModCenter.finite_support_apply_inv_out`: for a smooth
  linear form `l` and an open subgroup `H` that contains the centre, the function
  `x ↦ l (ρ(x⁻¹) w)` on the chosen representatives of `G ⧸ H` has finite support. One finite set
  serves for all `w` in a finitely generated submodule, by
  `exists_finset_forall_mem_apply_inv_out_eq_zero` in the same namespace.
* `exists_finset_eventually_matrixCoefficient_conj`, also in this namespace: for the same `l` and
  `H`, if `x⁻¹ h x` leaves every compact set modulo the centre as `h → g` and `x` does, then for `h`
  near `g` the function `x ↦ l (ρ(x⁻¹ h x) v)` on the chosen representatives of `G ⧸ H` does not
  depend on `h`, and it vanishes outside a finite set.
* `Representation.HasCompactMatrixCoefficientsModCenter.exists_isCompact_support_matrixCoefficient_subset`:
  if `G` is locally compact, the matrix coefficients of smooth linear forms for such a
  representation are supported in sets `C * Z(G)` with `C` compact.
* `Representation.hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial`: a nonzero trivial
  representation on a projective module (for instance over a field) is compact exactly when the
  group is compact.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, Definition 12 and Proposition 11, pp. 22–26. For the results
  on compactness modulo the centre, see Chapter II, §1.3, pp. 34–37.
* The proofs of
  `HasCompactMatrixCoefficientsModCenter.finiteDimensional_span_smoothAverage_of_scalar` and
  `HasCompactMatrixCoefficientsModCenter.isAdmissible_of_scalar` in the namespace
  `Representation` follow
  [`cpt_adm`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Functoriality/SmallRank/PadicGroups/JacquetModules/CuspidalSupport.lean#L165-L185)
  in the repository `constantterm/gln` (anonymous authors, Apache License 2.0), commit
  `2e2c0bf`. We replace the uniformizer torus for complex matrix groups by the full centre
  and use smooth matrix coefficients over an arbitrary field in place of `Cpt`.
-/

public section

open Function Module Set
open scoped MonoidAlgebra Pointwise

namespace Representation

/-- The matrix coefficients of a smooth representation are locally constant. The linear form need
not be smooth. -/
theorem isLocallyConstant_matrixCoefficient {A G V : Type*} [CommSemiring A] [Group G]
    [TopologicalSpace G] [ContinuousConstSMul G G] [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] (l : Dual A V) (v : V) :
    IsLocallyConstant (ρ.matrixCoefficient l v) := by
  simpa only [comp_def, ← matrixCoefficient_apply] using (ρ.isLocallyConstant_orbit v).comp l

section Defs

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

/-- A smooth representation is *compact* when the matrix coefficients `g ↦ l (ρ(g) v)` of all
smooth linear forms `l` and all vectors `v` are compactly supported. -/
class HasCompactMatrixCoefficients : Prop extends IsSmooth ρ where
  hasCompactSupport_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    HasCompactSupport (ρ.matrixCoefficient l v)

/-- A smooth representation is *compact modulo the centre* when the support of the matrix
coefficient of every smooth linear form `l` and every vector `v` has relatively compact image in
`G ⧸ Z(G)`. -/
class HasCompactMatrixCoefficientsModCenter : Prop extends IsSmooth ρ where
  isCompact_closure_image_support_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) : IsCompact (closure
      ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' support (ρ.matrixCoefficient l v)))

theorem hasCompactMatrixCoefficients_iff :
    HasCompactMatrixCoefficients ρ ↔
      IsSmooth ρ ∧ ∀ l ∈ ρ.dual.smoothVectors, ∀ v, HasCompactSupport (ρ.matrixCoefficient l v) :=
  ⟨fun h ↦ ⟨h.toIsSmooth, fun _ ↦ h.hasCompactSupport_matrixCoefficient⟩,
    fun ⟨_, h⟩ ↦ ⟨fun hl ↦ h _ hl⟩⟩

theorem hasCompactMatrixCoefficientsModCenter_iff :
    HasCompactMatrixCoefficientsModCenter ρ ↔
      IsSmooth ρ ∧ ∀ l ∈ ρ.dual.smoothVectors, ∀ v, IsCompact (closure
        ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' support (ρ.matrixCoefficient l v))) :=
  ⟨fun h ↦ ⟨h.toIsSmooth, fun _ ↦ h.isCompact_closure_image_support_matrixCoefficient⟩,
    fun ⟨_, h⟩ ↦ ⟨fun hl ↦ h _ hl⟩⟩

/-- Every smooth representation of a compact group, for instance of a finite group, is compact. -/
instance HasCompactMatrixCoefficients.of_compactSpace [CompactSpace G] [IsSmooth ρ] :
    HasCompactMatrixCoefficients ρ :=
  ⟨fun _ _ ↦ .of_compactSpace _⟩

/-- The zero representation is compact. -/
instance HasCompactMatrixCoefficients.of_subsingleton [Subsingleton V] :
    HasCompactMatrixCoefficients ρ :=
  ⟨fun {l} _ v ↦ by
    have h : ρ.matrixCoefficient l v = 0 := funext fun g ↦ by
      rw [Subsingleton.elim v 0, matrixCoefficient_zero_right, Pi.zero_apply]
    exact h ▸ HasCompactSupport.zero⟩

/-- A smooth representation of a group with compact central quotient, for instance of a commutative
group, is compact modulo the centre. -/
instance HasCompactMatrixCoefficientsModCenter.of_compactSpace_quotient_center
    [CompactSpace (G ⧸ Subgroup.center G)] [IsSmooth ρ] : HasCompactMatrixCoefficientsModCenter ρ :=
  ⟨fun _ _ ↦ isClosed_closure.isCompact⟩

/-- Every smooth representation of a commutative group is compact modulo the centre. -/
instance HasCompactMatrixCoefficientsModCenter.of_commGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] :
    HasCompactMatrixCoefficientsModCenter ρ :=
  have : Subsingleton (G ⧸ Subgroup.center G) :=
    QuotientGroup.subsingleton_iff.2 (CommGroup.center_eq_top (G := G))
  inferInstance

end Defs

section SmoothDual

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]

/-- The matrix coefficient of the smooth dual at the evaluation at a vector `v` and a smooth linear
form `f` is the matrix coefficient of `f` and `v`, composed with inversion. -/
@[simp]
theorem matrixCoefficient_smoothDual_smoothDualEval (f : ρ.dual.smoothVectors.toSubmodule) (v : V)
    (g : G) :
    ρ.smoothDual.matrixCoefficient (ρ.smoothDualEval v : Dual A ρ.dual.smoothVectors.toSubmodule)
      f g = ρ.matrixCoefficient (f : Dual A V) v g⁻¹ := by
  simp [matrixCoefficient_apply, Dual.transpose_apply]

end SmoothDual

section ModCenter

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

variable {ρ} in
/-- The left translation stabilizer of the support of a matrix coefficient is open if the linear
form is smooth. -/
theorem isOpen_stabilizer_support_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) : IsOpen (MulAction.stabilizer G (support (ρ.matrixCoefficient l v)) : Set G) := by
  -- The coefficient is invariant under left multiplication by the stabilizer of `l`.
  exact OpenSubgroup.isOpen_stabilizer_support_of_forall_mul_eq
    ⟨ρ.dual.stabilizer l, mem_smoothVectors_iff.1 hl⟩ fun _ hu ↦
      ρ.matrixCoefficient_mul_left _ _ (LinearMap.ext (mem_stabilizer_dual_iff.1 hu))

variable {ρ} in
/-- The support of a matrix coefficient is closed if the linear form is smooth. -/
theorem tsupport_matrixCoefficient_eq_support {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) : tsupport (ρ.matrixCoefficient l v) = support (ρ.matrixCoefficient l v) :=
  (IsClopen.of_isOpen_stabilizer
    (isOpen_stabilizer_support_matrixCoefficient hl v)).isClosed.closure_eq

variable {ρ} in
/-- The image of the support of a matrix coefficient in the coset space of a subgroup, for instance
of the centre, is closed if the linear form is smooth. -/
theorem isClosed_image_mk_support_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) (N : Subgroup G) :
    IsClosed ((QuotientGroup.mk : G → G ⧸ N) '' support (ρ.matrixCoefficient l v)) :=
  (QuotientGroup.isClopen_image_mk_of_isOpen_stabilizer N
    (isOpen_stabilizer_support_matrixCoefficient hl v)).isClosed

/-- A compact representation is compact modulo the centre. -/
instance HasCompactMatrixCoefficients.hasCompactMatrixCoefficientsModCenter
    [HasCompactMatrixCoefficients ρ] : HasCompactMatrixCoefficientsModCenter ρ :=
  ⟨fun hl v ↦ by
    have hc := HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient hl v
    rw [HasCompactSupport, tsupport_matrixCoefficient_eq_support hl] at hc
    rw [(isClosed_image_mk_support_matrixCoefficient hl v _).closure_eq]
    exact hc.image QuotientGroup.continuous_mk⟩

variable {ρ} in
/-- For a normal subgroup `N`, for instance the centre, the support of the coefficient of the smooth
dual at the evaluation at `v` and a smooth linear form `f` has relatively compact image in `G ⧸ N`
exactly when the support of the coefficient of `f` and `v` has. -/
theorem isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff [IsSmooth ρ]
    (N : Subgroup G) [N.Normal] (f : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) '' support (ρ.smoothDual.matrixCoefficient
      (ρ.smoothDualEval v : Dual A ρ.dual.smoothVectors.toSubmodule) f))) ↔
      IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) ''
        support (ρ.matrixCoefficient (f : Dual A V) v))) := by
  have he : (QuotientGroup.mk : G → G ⧸ N) '' support (ρ.smoothDual.matrixCoefficient
      (ρ.smoothDualEval v : Dual A ρ.dual.smoothVectors.toSubmodule) f) =
        ((QuotientGroup.mk : G → G ⧸ N) ''
          support (ρ.matrixCoefficient (f : Dual A V) v))⁻¹ := by
    rw [← QuotientGroup.coe_mk', ← Set.image_inv]
    congr 1
    ext g
    simp
  -- Both images are stable under left translation by open subgroups, so if one of them is compact,
  -- then so is its inverse.
  have h := QuotientGroup.isOpen_stabilizer_image_mk (N := N)
    (isOpen_stabilizer_support_matrixCoefficient f.property v)
  have h' := QuotientGroup.isOpen_stabilizer_image_mk (N := N)
    (isOpen_stabilizer_support_matrixCoefficient (ρ.smoothDualEval v).property f)
  rw [(isClosed_image_mk_support_matrixCoefficient (ρ.smoothDualEval v).property f _).closure_eq,
    (isClosed_image_mk_support_matrixCoefficient f.property v _).closure_eq]
  exact ⟨fun hc ↦ by simpa [he] using hc.inv_of_isOpen_stabilizer h',
    fun hc ↦ he ▸ hc.inv_of_isOpen_stabilizer h⟩

variable {ρ} in
/-- A smooth representation is compact if its smooth dual is. -/
theorem HasCompactMatrixCoefficients.of_smoothDual [IsSmooth ρ]
    [HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual] :
    HasCompactMatrixCoefficients ρ where
  hasCompactSupport_matrixCoefficient {l} hl v :=
    hasCompactSupport_def.2 <| QuotientGroup.isCompact_closure_image_mk_bot_iff.1 <|
      (isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff ⊥ ⟨l, hl⟩ v).1 <|
        QuotientGroup.isCompact_closure_image_mk_bot_iff.2 <| hasCompactSupport_def.1 <|
          hasCompactSupport_matrixCoefficient (ρ.smoothDualEval v).property _

variable {ρ} in
/-- **The smooth dual of a compact representation is compact** if every smooth linear form on it is
the evaluation at a vector. For admissible representations over a field this is
`Representation.HasCompactMatrixCoefficients.smoothDual`. -/
theorem HasCompactMatrixCoefficients.smoothDual_of_surjective [HasCompactMatrixCoefficients ρ]
    (h : Surjective ρ.smoothDualEval) :
    HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual where
  hasCompactSupport_matrixCoefficient {b} hb f := by
    obtain ⟨v, hv⟩ := h ⟨b, hb⟩
    obtain rfl : (ρ.smoothDualEval v : Dual A _) = b := congrArg Subtype.val hv
    exact hasCompactSupport_def.2 <| QuotientGroup.isCompact_closure_image_mk_bot_iff.1 <|
      (isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff ⊥ f v).2 <|
        QuotientGroup.isCompact_closure_image_mk_bot_iff.2 <| hasCompactSupport_def.1 <|
          hasCompactSupport_matrixCoefficient f.property v

variable {ρ} in
/-- Let `ρ` be compact modulo the centre, `l` a smooth linear form and `H` an open subgroup that
contains the centre. For a vector `w` only finitely many cosets `x ∈ G ⧸ H` satisfy
`l (ρ(x⁻¹) w) ≠ 0` at the chosen representative. -/
theorem HasCompactMatrixCoefficientsModCenter.finite_support_apply_inv_out
    [HasCompactMatrixCoefficientsModCenter ρ] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) (w : V) :
    (support fun x : G ⧸ (H : Subgroup G) ↦ l (ρ x.out⁻¹ w)).Finite := by
  have hc := isCompact_closure_image_support_matrixCoefficient hl w
  rw [(isClosed_image_mk_support_matrixCoefficient hl w _).closure_eq] at hc
  -- The image of the support is stable under an open subgroup, so its inverse is compact too.
  refine (QuotientGroup.finite_setOf_mk_out_mem H hH (hc.inv_of_isOpen_stabilizer
    (QuotientGroup.isOpen_stabilizer_image_mk
      (isOpen_stabilizer_support_matrixCoefficient hl w)))).subset fun x hx ↦ ?_
  exact ⟨x.out⁻¹, by simpa [matrixCoefficient_apply] using hx, rfl⟩

variable {ρ} in
/-- Let `ρ` be compact modulo the centre, `l` a smooth linear form and `H` an open subgroup that
contains the centre. For a finitely generated submodule `W` there is a finite set of cosets in
`G ⧸ H` such that `l (ρ(x⁻¹) w) = 0` for all `w ∈ W` and the chosen representative `x` of every
other coset. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_finset_forall_mem_apply_inv_out_eq_zero
    [HasCompactMatrixCoefficientsModCenter ρ] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) {W : Submodule A V} (hW : W.FG) :
    ∃ S : Finset (G ⧸ (H : Subgroup G)), ∀ w ∈ W, ∀ x ∉ S, l (ρ x.out⁻¹ w) = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hW
  have hfin (w : V) := finite_support_apply_inv_out H hH hl w
  refine ⟨s.biUnion fun w ↦ (hfin w).toFinset, fun w hw x hx ↦ ?_⟩
  have hle : Submodule.span A (s : Set V) ≤ LinearMap.ker (l ∘ₗ ρ x.out⁻¹) :=
    Submodule.span_le.2 fun w hw ↦ by
      by_contra h0
      exact hx (Finset.mem_biUnion.2 ⟨w, hw, by simpa using h0⟩)
  simpa using hle hw

open Filter Topology in
variable {ρ} in
/-- **Orbital sums are locally constant.** Let `φ` be a matrix coefficient of a representation that
is compact modulo the centre, for a smooth linear form, and let `H` be an open subgroup that
contains the centre. Suppose that `x⁻¹ h x` tends to infinity modulo the centre when `h` tends to
`g` and `x` tends to infinity modulo the centre. Then for all `h` near `g` the function
`x ↦ φ(x⁻¹ h x)` on the chosen representatives of `G ⧸ H` is the one for `g`, and it vanishes
outside a fixed finite set. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_finset_eventually_matrixCoefficient_conj
    [HasCompactMatrixCoefficientsModCenter ρ] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) {g : G}
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ Subgroup.center G))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) :
    ∃ S : Finset (G ⧸ (H : Subgroup G)), ∀ᶠ h in 𝓝 g, ∀ x : G ⧸ (H : Subgroup G),
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) =
          ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out) ∧
        (x ∉ S → ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) = 0) := by
  obtain ⟨U, hU, T, ⟨T', hT', hTT'⟩, hUT⟩ := mem_prod_iff.1
    (hg (isCompact_closure_image_support_matrixCoefficient hl v).compl_mem_cocompact)
  obtain ⟨C, hC, hCT⟩ := mem_cocompact.1 hT'
  have hfin := QuotientGroup.finite_setOf_mk_out_mem H hH hC
  have hzero (h : G) (hh : h ∈ U) (x : G ⧸ (H : Subgroup G)) (hx : x ∉ hfin.toFinset) :
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) = 0 := by
    by_contra h0
    have hxC : (x.out : G ⧸ Subgroup.center G) ∈ Cᶜ := by simpa using hx
    exact hUT (Set.mk_mem_prod hh (hTT' (hCT hxC))) (subset_closure ⟨_, h0, rfl⟩)
  have hloc (x : G ⧸ (H : Subgroup G)) : ∀ᶠ h in 𝓝 g,
      ρ.matrixCoefficient l v (x.out⁻¹ * h * x.out) =
        ρ.matrixCoefficient l v (x.out⁻¹ * g * x.out) := by
    have h := (((ρ.isLocallyConstant_orbit v).comp l).comp_continuous
      (f := fun h ↦ x.out⁻¹ * h * x.out) (by fun_prop)).eventually_eq g
    simpa [matrixCoefficient_apply] using h
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hU, (eventually_all_finset hfin.toFinset).2 fun x _ ↦ hloc x] with h hh hS x
  refine ⟨?_, hzero h hh x⟩
  by_cases hx : x ∈ hfin.toFinset
  · exact hS x hx
  · rw [hzero h hh x hx, hzero g (mem_of_mem_nhds hU) x hx]

variable {ρ} in
/-- Let `ρ` be a representation of a locally compact group `G` that is compact modulo the centre.
The matrix coefficients `g ↦ l(ρ(g) v)` with `l` a smooth linear form are supported in sets
`C * Z(G)` with `C` compact. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_isCompact_support_matrixCoefficient_subset
    [WeaklyLocallyCompactSpace G] [HasCompactMatrixCoefficientsModCenter ρ] {l : Dual A V}
    (hl : l ∈ ρ.dual.smoothVectors) (v : V) : ∃ C : Set G, IsCompact C ∧
      support (ρ.matrixCoefficient l v) ⊆ C * (Subgroup.center G : Set G) := by
  obtain ⟨C, hC, h⟩ := QuotientGroup.exists_isCompact_subset_image_mk
    (isCompact_closure_image_support_matrixCoefficient hl v)
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨c, hc, hcg⟩ := h (subset_closure (mem_image_of_mem _ hg))
  exact ⟨c, hc, c⁻¹ * g, QuotientGroup.eq.1 hcg, mul_inv_cancel_left c g⟩

end ModCenter

section Quotient

variable {A G V W : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- A quotient of a compact representation is compact. -/
theorem HasCompactMatrixCoefficients.of_surjective [HasCompactMatrixCoefficients ρ]
    (f : ρ.IntertwiningMap σ) (hf : Surjective f) : HasCompactMatrixCoefficients σ where
  toIsSmooth := .of_surjective f hf
  hasCompactSupport_matrixCoefficient hl w := by
    obtain ⟨v, rfl⟩ := hf w
    rw [← f.matrixCoefficient_dualMap]
    exact hasCompactSupport_matrixCoefficient (f.dualMap_mem_smoothVectors hl) v

/-- Compactness is invariant under equivalence of representations. -/
theorem Equiv.hasCompactMatrixCoefficients_iff (e : ρ.Equiv σ) :
    HasCompactMatrixCoefficients ρ ↔ HasCompactMatrixCoefficients σ :=
  ⟨fun _ ↦ .of_surjective e.toIntertwiningMap e.surjective,
    fun _ ↦ .of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- A quotient of a representation that is compact modulo the centre is again so. -/
theorem HasCompactMatrixCoefficientsModCenter.of_surjective
    [HasCompactMatrixCoefficientsModCenter ρ] (f : ρ.IntertwiningMap σ) (hf : Surjective f) :
    HasCompactMatrixCoefficientsModCenter σ where
  toIsSmooth := .of_surjective f hf
  isCompact_closure_image_support_matrixCoefficient hl w := by
    obtain ⟨v, rfl⟩ := hf w
    rw [← f.matrixCoefficient_dualMap]
    exact isCompact_closure_image_support_matrixCoefficient (f.dualMap_mem_smoothVectors hl) v

/-- Compactness modulo the centre is invariant under equivalence of representations. -/
theorem Equiv.hasCompactMatrixCoefficientsModCenter_iff (e : ρ.Equiv σ) :
    HasCompactMatrixCoefficientsModCenter ρ ↔ HasCompactMatrixCoefficientsModCenter σ :=
  ⟨fun _ ↦ .of_surjective e.toIntertwiningMap e.surjective,
    fun _ ↦ .of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- The direct sum of two compact representations is compact. -/
instance HasCompactMatrixCoefficients.prod [HasCompactMatrixCoefficients ρ]
    [HasCompactMatrixCoefficients σ] : HasCompactMatrixCoefficients (ρ.prod σ) where
  hasCompactSupport_matrixCoefficient {l} hl x := by
    rw [matrixCoefficient_prod]
    exact (hasCompactSupport_matrixCoefficient
        ((IntertwiningMap.inl A ρ σ).dualMap_mem_smoothVectors hl) x.1).add
      (hasCompactSupport_matrixCoefficient
        ((IntertwiningMap.inr A ρ σ).dualMap_mem_smoothVectors hl) x.2)

/-- The direct sum of two representations that are compact modulo the centre is again so. -/
instance HasCompactMatrixCoefficientsModCenter.prod [HasCompactMatrixCoefficientsModCenter ρ]
    [HasCompactMatrixCoefficientsModCenter σ] :
    HasCompactMatrixCoefficientsModCenter (ρ.prod σ) where
  isCompact_closure_image_support_matrixCoefficient {l} hl x := by
    rw [matrixCoefficient_prod]
    refine ((isCompact_closure_image_support_matrixCoefficient
        ((IntertwiningMap.inl A ρ σ).dualMap_mem_smoothVectors hl) x.1).union
      (isCompact_closure_image_support_matrixCoefficient
        ((IntertwiningMap.inr A ρ σ).dualMap_mem_smoothVectors hl) x.2)).of_isClosed_subset
      isClosed_closure ?_
    rw [← closure_union, ← image_union]
    exact closure_mono (image_mono (support_add _ _))

end Quotient

section Average

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] {ρ : Representation A G V} [IsSmooth ρ]

/-- Suppose that some compact open subgroup of `G` has invertible pro-order in `A`. If, for every
such subgroup `K`, all the functions `g ↦ e_K (ρ(g) v)` of a smooth representation are compactly
supported, then the representation is compact. -/
theorem HasCompactMatrixCoefficients.of_hasCompactSupport_smoothAverage {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀)
    (h : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K) (v : V),
      HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)) :
    HasCompactMatrixCoefficients ρ where
  hasCompactSupport_matrixCoefficient {l} hl v := by
    -- `l` does not change when its argument is averaged over a suitable `K`.
    obtain ⟨K, _, hK, hKl⟩ := ρ.exists_openSubgroup_comp_smoothAverage_eq hU₀ hA hl
    have he : ρ.matrixCoefficient l v =
        l ∘ fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) :=
      funext fun g ↦ by
        rw [comp_apply, ← LinearMap.comp_apply l, hKl, matrixCoefficient_apply]
    rw [he]
    exact (h K hK v).comp_left (map_zero l)

end Average

section Field

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

namespace HasCompactMatrixCoefficients

/-- For a compact representation and every open subgroup `K`, the class of `ρ(g) v` in the
coinvariants `V_K` is a compactly supported function of `g`. -/
theorem hasCompactSupport_coinvariantsMk [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    (v : V) :
    HasCompactSupport fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v) :=
  K.hasCompactSupport_of_forall_dual (k := k)
    (fun u hu g ↦ ρ.coinvariantsMk_map_mul_apply K.toSubgroup.subtype ⟨u, hu⟩ g v) fun l ↦ by
      simpa only [funext (ρ.matrixCoefficient_apply _ v), LinearMap.comp_apply] using
        hasCompactSupport_matrixCoefficient (ρ.comp_coinvariantsMk_mem_smoothVectors_dual K l) v

/-- **The orbit of a vector of a compact representation is finite in the coinvariants of an open
subgroup.** For every open subgroup `K`, the vectors `ρ(g) v`, `g ∈ G`, have only finitely many
classes in `V_K`. -/
theorem finite_range_coinvariantsMk [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G) (v : V) :
    (range fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v)).Finite :=
  LocallyConstant.finite_range_of_hasCompactSupport
    (f := ⟨_, (ρ.isLocallyConstant_orbit v).comp _⟩) (hasCompactSupport_coinvariantsMk K v)

/-- **The averaged orbit of a vector of a compact representation is finite.** For a compact open
subgroup `K` of invertible pro-order, there are only finitely many vectors `e_K (ρ(g) v)`,
`g ∈ G`. -/
theorem finite_range_smoothAverage [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)).Finite := by
  simpa only [← range_comp, comp_def, coe_coinvariantsEquivInvariants_mk] using
    (finite_range_coinvariantsMk K v).image fun x ↦
      (coinvariantsEquivInvariants (ρ.comp (K : Subgroup G).subtype) hK x : V)

/-- **The averaged orbit of a vector of a compact representation spans a finite-dimensional
space.** For a compact open subgroup `K` of invertible pro-order, the vectors `e_K (ρ(g) v)`,
`g ∈ G`, span a finite-dimensional subspace of `V^K`. -/
theorem finiteDimensional_span_smoothAverage [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) :=
  FiniteDimensional.span_of_finite k (finite_range_smoothAverage K hK v)

/-- For a compact representation and a compact open subgroup `K` of invertible pro-order, the
function `g ↦ e_K (ρ(g) v)` is compactly supported. -/
theorem hasCompactSupport_smoothAverage [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) := by
  rw [hasCompactSupport_def, support_smoothAverage_eq_support_coinvariantsMk,
    ← hasCompactSupport_def]
  exact hasCompactSupport_coinvariantsMk K v

/-- **The vectors of a finitely generated compact representation fixed by `K` form a
finite-dimensional space**, for a compact open subgroup `K` of invertible pro-order. -/
theorem finiteDimensional_invariants [HasCompactMatrixCoefficients ρ]
    [Module.Finite k[G] ρ.asModule] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K) :
    FiniteDimensional k (invariants (ρ.comp (K : Subgroup G).subtype)) := by
  exact finite_invariants_of_span_smoothAverage K.toSubgroup hK
    (finiteDimensional_span_smoothAverage K hK)

/-- **Finitely generated compact representations are admissible** if some compact open subgroup
has invertible pro-order in the coefficient field. -/
theorem isAdmissible [HasCompactMatrixCoefficients ρ] [Module.Finite k[G] ρ.asModule]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) :
    IsAdmissible ρ := by
  apply IsAdmissible.of_span_smoothAverage U₀ hU₀ hA
  intro K _ hK
  exact finiteDimensional_span_smoothAverage K hK

end HasCompactMatrixCoefficients

namespace HasCompactMatrixCoefficientsModCenter

variable [HasCompactMatrixCoefficientsModCenter ρ]

/-- For a representation over a field that is compact modulo the centre and an open subgroup `K`,
the classes of `ρ(g) v` in the coinvariants `V_K` are zero for `g` outside a set with relatively
compact image in `G ⧸ Z(G)`. -/
theorem isCompact_closure_image_support_coinvariantsMk (K : OpenSubgroup G) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v))) :=
  K.isCompact_closure_image_mk_support_of_forall_dual (k := k)
    (fun u hu g ↦ ρ.coinvariantsMk_map_mul_apply K.toSubgroup.subtype ⟨u, hu⟩ g v) fun l ↦ by
      simpa only [funext (ρ.matrixCoefficient_apply _ v), LinearMap.comp_apply] using
        isCompact_closure_image_support_matrixCoefficient
          (ρ.comp_coinvariantsMk_mem_smoothVectors_dual K l) v

/-- For a representation over a field that is compact modulo the centre and a compact open subgroup
`K` of invertible pro-order, the support of `g ↦ e_K (ρ(g) v)` has relatively compact image in
`G ⧸ Z(G)`. -/
theorem isCompact_closure_image_support_smoothAverage
    (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  rw [support_smoothAverage_eq_support_coinvariantsMk]
  exact isCompact_closure_image_support_coinvariantsMk K v

/-- For a central eigenvector of a representation compact modulo the centre, the averaged orbit
spans a finite-dimensional space for each compact open subgroup of invertible pro-order. -/
theorem finiteDimensional_span_smoothAverage_of_scalar
    (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V)
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ρ z v = c • v) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  set φ : G → V := fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)
  have : WeaklyLocallyCompactSpace G := ⟨fun g ↦
    ⟨g • (K : Set G), (isCompact_iff_compactSpace.2 ‹CompactSpace K›).smul g,
      smul_mem_nhds_self.2 K.mem_nhds_one⟩⟩
  -- The averages `e_K (ρ(y) v)` for `y` in a compact set `L` are finitely many, and the other ones
  -- are zero or scalar multiples of these.
  obtain ⟨L, hL, hcover⟩ := QuotientGroup.exists_isCompact_subset_image_mk
    (isCompact_closure_image_support_smoothAverage (ρ := ρ) K hK v)
  have hφ : IsLocallyConstant φ := (ρ.isLocallyConstant_orbit v).comp _
  have := FiniteDimensional.span_of_finite k (hφ.finite_image_of_isCompact hL)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (φ '' L))
    (Submodule.span_le.2 (range_subset_iff.2 fun g ↦ ?_))
  by_cases hg : g ∈ support φ
  · obtain ⟨y, hy, he⟩ := hcover (subset_closure (mem_image_of_mem _ hg))
    obtain ⟨c, h⟩ := hz (y⁻¹ * g) (QuotientGroup.eq.1 he)
    have heq : ρ g v = c • ρ y v := calc
      _ = ρ y (ρ (y⁻¹ * g) v) := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      _ = c • ρ y v := by rw [h, map_smul]
    have hφg : φ g = c • φ y := by simp only [φ, heq, map_smul]
    rw [hφg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hy))
  · rw [notMem_support.1 hg]
    exact Submodule.zero_mem _

/-- A finitely generated representation compact modulo the centre with scalar central action
is admissible if some compact open subgroup has invertible pro-order. -/
theorem isAdmissible_of_scalar [Module.Finite k[G] ρ.asModule]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀)
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w) : IsAdmissible ρ := by
  apply IsAdmissible.of_span_smoothAverage U₀ hU₀ hA
  intro K _ hK v
  refine finiteDimensional_span_smoothAverage_of_scalar K hK v fun z hz' ↦ ?_
  obtain ⟨c, hc⟩ := hz z hz'
  exact ⟨c, hc v⟩

/-- An irreducible representation compact modulo the centre over an uncountable algebraically
closed field is admissible if every open subgroup has countable index and some compact open
subgroup has invertible pro-order. -/
theorem isAdmissible_of_isIrreducible [IsAlgClosed k] [Uncountable k] [ρ.IsIrreducible]
    (U₀ : OpenSubgroup G) (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀)
    (hcount : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    IsAdmissible ρ := by
  obtain ⟨ω, ⟨_, hω⟩, _⟩ :=
    IsIrreducible.existsUnique_centralCharacter_of_isSmooth (ρ := ρ) hcount
  exact isAdmissible_of_scalar U₀ hU₀ hA fun z hz ↦ ⟨↑(ω ⟨z, hz⟩), hω ⟨z, hz⟩⟩

end HasCompactMatrixCoefficientsModCenter

namespace HasCompactMatrixCoefficients

/-- A representation embedding into a compact one is compact, over a field in which the compact
open subgroups of `G` of invertible pro-order form a neighbourhood basis of `1`: smooth linear forms
then extend to smooth linear forms. -/
theorem of_injective [HasCompactMatrixCoefficients σ] (hG : TauCeti.HasCofinalUnitProOrder k G)
    (f : ρ.IntertwiningMap σ) (hf : Injective f) : HasCompactMatrixCoefficients ρ where
  toIsSmooth := .of_injective f hf
  hasCompactSupport_matrixCoefficient {l} hl v := by
    obtain ⟨m, hm, rfl⟩ := f.exists_dualMap_eq_of_injective hf hG hl
    rw [f.matrixCoefficient_dualMap]
    exact hasCompactSupport_matrixCoefficient hm (f v)

end HasCompactMatrixCoefficients

/-- A representation embedding into one that is compact modulo the centre is again so, over a field
in which the compact open subgroups of `G` of invertible pro-order form a neighbourhood basis of
`1`. -/
theorem HasCompactMatrixCoefficientsModCenter.of_injective [HasCompactMatrixCoefficientsModCenter σ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (f : ρ.IntertwiningMap σ) (hf : Injective f) :
    HasCompactMatrixCoefficientsModCenter ρ where
  toIsSmooth := .of_injective f hf
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    obtain ⟨m, hm, rfl⟩ := f.exists_dualMap_eq_of_injective hf hG hl
    rw [f.matrixCoefficient_dualMap]
    exact isCompact_closure_image_support_matrixCoefficient hm (f v)

/-- **Compactness in terms of averages.** Suppose that some compact open subgroup of `G` has
invertible pro-order in the field `k`. A smooth representation is compact if and only if the
function `g ↦ e_K (ρ(g) v)` is compactly supported for every vector `v` and every such subgroup `K`,
with averaging projector `e_K`. -/
theorem hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage [IsSmooth ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficients ρ ↔
      ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V),
        HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) :=
  ⟨fun _ K _ hK v ↦ HasCompactMatrixCoefficients.hasCompactSupport_smoothAverage K hK v,
    fun h ↦ .of_hasCompactSupport_smoothAverage hU₀ hA h⟩

/-- **The smooth dual of an admissible compact representation is compact**, over a field in which
some compact open subgroup of `G` has invertible pro-order. -/
theorem HasCompactMatrixCoefficients.smoothDual [HasCompactMatrixCoefficients ρ] [IsAdmissible ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
  .smoothDual_of_surjective (ρ.smoothDualEval_surjective hU₀ hA)

/-- An admissible representation is compact if and only if its smooth dual is, over a field in which
some compact open subgroup of `G` has invertible pro-order. -/
theorem hasCompactMatrixCoefficients_smoothDual_iff [IsAdmissible ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔
      HasCompactMatrixCoefficients ρ :=
  ⟨fun _ ↦ .of_smoothDual, fun _ ↦ .smoothDual hU₀ hA⟩

end Field

section Coset

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V]
  (ρ : Representation A G V) [HasCompactMatrixCoefficients ρ]
  (K : OpenSubgroup G) (l : Dual A V) (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l)

variable {ρ K l} in
/-- An open subgroup fixing a nonzero linear form on a compact representation is compact. -/
theorem HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual
    (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer l) (hl0 : l ≠ 0) : IsCompact (K : Set G) := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hl0
  have hs : l ∈ ρ.dual.smoothVectors := mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hl⟩
  -- The matrix coefficient of `l` and `w` is constant on `K`, with the value `l w ≠ 0`.
  refine (hasCompactSupport_matrixCoefficient hs w).isCompact.of_isClosed_subset K.isClosed
    fun k hk ↦ subset_tsupport _ ?_
  have h := mem_stabilizer_dual_iff.1 (hl hk) w
  rwa [mem_support, matrixCoefficient_apply, h]

omit [SeparatelyContinuousMul G] [HasCompactMatrixCoefficients ρ] in
include hl in
private theorem apply_out_inv_apply (g : G) (w : V) :
    l (ρ (g : G ⧸ (K : Subgroup G)).out⁻¹ w) = l (ρ g⁻¹ w) := by
  simpa only [dual_apply, Dual.transpose_apply, LinearMap.comp_apply] using
    LinearMap.congr_fun (ρ.dual.apply_out_mk_of_le_stabilizer hl g) w

include hl in
private theorem finite_support_coset (w : V) :
    (support fun x : G ⧸ (K : Subgroup G) ↦ l (ρ x.out⁻¹ w)).Finite := by
  have hs : l ∈ ρ.dual.smoothVectors := mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hl⟩
  have hc := (HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient hs w).isCompact
  -- The map `g ↦ g⁻¹ K` is constant on the open sets `K g`, so it is finite on a compact set.
  refine (K.isLocallyConstant_mk_inv.finite_image_of_isCompact hc).subset fun x hx ↦
    ⟨x.out⁻¹, subset_tsupport _ ?_, by simp⟩
  simpa only [mem_support, matrixCoefficient_apply] using hx

/-- For a compact representation `ρ` and a linear form `l` fixed by the open subgroup `K`, the
intertwining map from `ρ` to the permutation representation on `G ⧸ K` whose value at `w` has the
coefficient `l (ρ g⁻¹ w)` at the coset `g K`. -/
noncomputable def cosetMatrixCoefficient :
    IntertwiningMap ρ (ofMulAction A G (G ⧸ (K : Subgroup G))) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ _
    { toFun w := .ofCoeff (Finsupp.ofSupportFinite _ (finite_support_coset ρ K l hl w))
      map_add' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe]
      map_smul' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe] }
    fun g w ↦ by
      ext x
      induction x using QuotientGroup.induction_on with | H h =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_ofMulAction, MonoidAlgebra.coeff_ofCoeff,
        Finsupp.ofSupportFinite_coe, MulAction.Quotient.smul_coe, smul_eq_mul,
        apply_out_inv_apply ρ K l hl, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

@[simp]
theorem coeff_cosetMatrixCoefficient_apply (w : V) (g : G) :
    (ρ.cosetMatrixCoefficient K l hl w).coeff (g : G ⧸ (K : Subgroup G)) = l (ρ g⁻¹ w) := by
  simp [cosetMatrixCoefficient, Finsupp.ofSupportFinite_coe, apply_out_inv_apply ρ K l hl]

/-- **The universal property of `Representation.cosetMatrixCoefficient`.** An intertwining map from
`ρ` to the permutation representation on `G ⧸ K` is the map given by the matrix coefficients of `l`
exactly when its coefficient at the coset `K` is `l`. -/
theorem eq_cosetMatrixCoefficient_iff
    {f : IntertwiningMap ρ (ofMulAction A G (G ⧸ (K : Subgroup G)))} :
    f = ρ.cosetMatrixCoefficient K l hl ↔
      ∀ w, (f w).coeff ((1 : G) : G ⧸ (K : Subgroup G)) = l w := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · rw [h, coeff_cosetMatrixCoefficient_apply, inv_one, map_one, one_apply_eq_self]
  · ext w x
    induction x using QuotientGroup.induction_on with | H g =>
    -- The coefficient of `f w` at `g K` is the coefficient of `f (ρ g⁻¹ w)` at `K`.
    have hg := h (ρ g⁻¹ w)
    rw [f.isIntertwining, coeff_ofMulAction, inv_inv, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one] at hg
    exact hg.trans (ρ.coeff_cosetMatrixCoefficient_apply K l hl w g).symm

/-- The map given by the matrix coefficients of `l` is zero only for `l = 0`. -/
@[simp]
theorem cosetMatrixCoefficient_eq_zero_iff : ρ.cosetMatrixCoefficient K l hl = 0 ↔ l = 0 := by
  simpa [eq_comm, LinearMap.ext_iff] using ρ.eq_cosetMatrixCoefficient_iff K l hl (f := 0)

end Coset

section Trivial

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V]

/-- **A nonzero trivial representation is compact exactly when the group is compact**: its nonzero
matrix coefficients are nonzero constants. The representation space is assumed projective, which is
automatic over a field; this provides a linear form that does not vanish at a given nonzero
vector. -/
theorem hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial [Module.Projective A V]
    [Nontrivial V] {ρ : Representation A G V} [ρ.IsTrivial] :
    HasCompactMatrixCoefficients ρ ↔ CompactSpace G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero A hv
  have hls : l ∈ ρ.dual.smoothVectors := by
    rw [smoothVectors_dual_eq_top_of_isTrivial]
    exact Submodule.mem_top
  have hsupp : support (ρ.matrixCoefficient l v) = univ :=
    eq_univ_of_forall fun g ↦ by rwa [mem_support, matrixCoefficient_apply, isTrivial_apply]
  have hc := (HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient hls v).isCompact
  rw [tsupport, hsupp, closure_univ] at hc
  exact ⟨hc⟩

end Trivial

end Representation
