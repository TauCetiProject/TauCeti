/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Smooth representations with compactly supported matrix coefficients

Let `ρ` be a smooth representation of a topological group `G` on `V`. The *matrix coefficient* of a
linear form `l` and a vector `v` is the function `g ↦ l (ρ(g) v)` on `G`
(`Representation.matrixCoefficient`); for a topological group, replacing `g` by `g⁻¹` does not
affect any of the conditions below. The representation is *compact*
(`Representation.HasCompactMatrixCoefficients`) when the matrix coefficients of all smooth linear
forms are compactly supported, and *compact modulo the centre*
(`Representation.HasCompactMatrixCoefficientsModCenter`) when the support of every such coefficient
has relatively compact image in `G ⧸ Z(G)`. The second is the condition satisfied by the cuspidal
representations of a reductive `p`-adic group; it is weaker, since every smooth representation of a
commutative group is compact modulo the centre, while a nonzero trivial representation on a
projective module (for instance over a field) is compact only when `G` is compact.

Suppose that the compact open subgroups of `G` whose pro-order is invertible in the coefficient
field `k` form a neighbourhood basis of `1`; this holds for every locally profinite group when `k`
has characteristic zero. Let `e_K` be the averaging projector onto the vectors fixed by such a
subgroup `K`. Then `ρ` is compact exactly when all the functions `g ↦ e_K (ρ(g) v)` are compactly
supported. For a compact representation the values of each of these functions span a
finite-dimensional space. As `V^K = e_K V`, a finitely generated compact representation is therefore
admissible.

## Main definitions

* `Representation.HasCompactMatrixCoefficients`: smooth with compactly supported matrix
  coefficients.
* `Representation.HasCompactMatrixCoefficientsModCenter`: smooth with matrix coefficients supported
  in sets that are relatively compact modulo the centre.
* `Representation.cosetMatrixCoefficient`: for a compact representation and a linear form `l` fixed
  by an open subgroup `K`, the intertwining map `w ↦ ∑ l (ρ(g⁻¹) w) [g K]` to the permutation
  representation on `G ⧸ K`.

## Main results

* `Representation.hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage`: the
  description by the functions `g ↦ e_K (ρ(g) v)`.
* `Representation.HasCompactMatrixCoefficients.finiteDimensional_span_smoothAverage`: the values of
  `g ↦ e_K (ρ(g) v)` span a finite-dimensional space.
* `Representation.HasCompactMatrixCoefficients.finiteDimensional_invariants`: the vectors of a
  finitely generated compact representation fixed by `K` form a finite-dimensional space.
* `Representation.HasCompactMatrixCoefficients.isAdmissible`: a finitely generated compact
  representation is admissible.
* `Representation.HasCompactMatrixCoefficientsModCenter.isAdmissible_of_scalar`: under the
  same cofinality hypothesis, a finitely generated representation compact modulo the centre
  is admissible if the centre acts by scalars.
* `Representation.HasCompactMatrixCoefficientsModCenter.isAdmissible_of_isIrreducible`:
  under the same cofinality hypothesis, if every open subgroup has countable index and
  the field is uncountable and algebraically closed, every irreducible representation
  compact modulo the centre is admissible.
* `Representation.HasCompactMatrixCoefficients.smoothDual`: the smooth dual of an admissible compact
  representation is compact.
* `Representation.HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual`: an open subgroup
  fixing a nonzero linear form on a compact representation is compact.
* `Representation.eq_cosetMatrixCoefficient_iff`: an intertwining map to the permutation
  representation on `G ⧸ K` is determined by its coefficient at the coset `K`.
* `Representation.HasCompactMatrixCoefficients.of_surjective`: quotients of compact representations
  are compact.
* `Representation.HasCompactMatrixCoefficients.of_injective`: subrepresentations of compact
  representations are compact, under the assumption on `G` and `k` above.
* `Representation.HasCompactMatrixCoefficientsModCenter.of_surjective` and
  `Representation.HasCompactMatrixCoefficientsModCenter.of_injective`: the same for compactness
  modulo the centre.
* `Representation.hasCompactMatrixCoefficients_iff_compactSpace_of_isTrivial`: a nonzero trivial
  representation on a projective module (for instance over a field) is compact exactly when the
  group is compact.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, Definition 12 and Proposition 11, pp. 22–26,
  and Chapter II, §1.3, pp. 34–37.
* The proof follows [`cpt_adm`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Functoriality/SmallRank/PadicGroups/JacquetModules/CuspidalSupport.lean#L165-L185)
  in the repository `constantterm/gln` (anonymous authors, Apache License 2.0), commit
  `2e2c0bf`. We replace the uniformizer torus for complex matrix groups by the full centre
  and use smooth matrix coefficients over an arbitrary field in place of `Cpt`.
-/

public section

open Function Module Set
open scoped MonoidAlgebra

namespace Representation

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

section ModCenter

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

/-- A compact representation is compact modulo the centre. -/
instance HasCompactMatrixCoefficients.hasCompactMatrixCoefficientsModCenter
    [HasCompactMatrixCoefficients ρ] : HasCompactMatrixCoefficientsModCenter ρ :=
  ⟨fun hl v ↦
    ((HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient hl v).isCompact.image
      QuotientGroup.continuous_mk).closure_of_subset (image_mono subset_closure)⟩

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

/-- Suppose that the compact open subgroups of `G` of invertible pro-order in `A` form a
neighbourhood basis of `1`. If, for every such subgroup `K`, all the functions `g ↦ e_K (ρ(g) v)` of
a smooth representation are compactly supported, then the representation is compact. -/
theorem HasCompactMatrixCoefficients.of_hasCompactSupport_smoothAverage
    (hG : TauCeti.HasCofinalUnitProOrder A G)
    (h : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K) (v : V),
      HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)) :
    HasCompactMatrixCoefficients ρ where
  hasCompactSupport_matrixCoefficient {l} hl v := by
    obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    -- `l` is fixed by `K`, so it does not change when its argument is averaged over `K`.
    have hl' (w : V) : l (smoothAverage (ρ.comp (K : Subgroup G).subtype) hK w) = l w :=
      map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK l fun k ↦ by
        have hk := LinearMap.congr_fun (mem_stabilizer.1 (hKl (inv_mem k.property))) w
        rwa [dual_apply, Dual.transpose_apply, inv_inv] at hk
    have he : ρ.matrixCoefficient l v =
        l ∘ fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) :=
      funext fun g ↦ by rw [comp_apply, hl', matrixCoefficient_apply]
    rw [he]
    exact (h K hK v).comp_left (map_zero l)

end Average

section Field

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- For a smooth orbit, it suffices to bound its span on each smooth coefficient support
separately before averaging over the compact open subgroup of invertible pro-order. -/
private theorem finiteDimensional_span_smoothAverage_of_support [IsSmooth ρ]
    (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V)
    (h : ∀ l ∈ ρ.dual.smoothVectors, ∃ t : Set V, t.Finite ∧
      ∀ g ∈ support (ρ.matrixCoefficient l v), ρ g v ∈ Submodule.span k t) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  set φ : G → V := fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)
  -- Take a basis `b` of the span consisting of values of `φ`, and a linear form `l` equal to `1`
  -- on `b`. The coefficient of `l ∘ e_K` is nonzero wherever `φ` takes a value in `b`.
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent k (range φ)
  obtain ⟨l, hl⟩ := ((Basis.span hli).constr k fun _ ↦ (1 : k)).exists_extend
  have hl1 (x : V) (hx : x ∈ range ((↑) : b → V)) : l x = 1 := by
    obtain ⟨i, rfl⟩ := hx
    have h := (Basis.span hli).constr_basis k (fun _ ↦ (1 : k)) i
    rwa [← hl, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at h
  obtain ⟨t, ht, hmem⟩ := h _ (ρ.comp_smoothAverage_mem_smoothVectors_dual K hK l)
  have := FiniteDimensional.span_of_finite k ht
  rw [← hspan]
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span k t).map (smoothAverage (ρ.comp (K : Subgroup G).subtype) hK))
    (Submodule.span_le.2 fun x hx ↦ ?_)
  obtain ⟨g, rfl⟩ := hb hx
  refine ⟨ρ g v, hmem g ?_, rfl⟩
  rw [mem_support, matrixCoefficient_apply, LinearMap.comp_apply]
  exact (hl1 _ ⟨⟨_, hx⟩, rfl⟩).trans_ne one_ne_zero

/-- For a finitely generated smooth representation, finite-dimensional averaged orbit spans
give finite-dimensional invariants under a compact open subgroup of invertible pro-order. -/
private theorem finiteDimensional_invariants_of_span_smoothAverage [IsSmooth ρ]
    [Module.Finite k[G] ρ.asModule] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K)
    (hfin : ∀ v : V, FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)))) :
    FiniteDimensional k (invariants (ρ.comp (K : Subgroup G).subtype)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[G]) (M := ρ.asModule)
  -- `V` is spanned by the translates of the generators, so `V^K = e_K V` is spanned by the
  -- averages of these translates.
  have h : invariants (ρ.comp (K : Subgroup G).subtype) = ⨆ v ∈ s, Submodule.span k (range
      fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK
        (ρ g (ρ.asModuleEquiv v))) := by
    rw [← range_smoothAverage (ρ.comp (K : Subgroup G).subtype) hK, LinearMap.range_eq_map]
    rw [← ρ.span_biUnion_range_apply_eq_top hs, Submodule.map_span, image_iUnion₂,
      Submodule.span_iUnion₂]
    refine biSup_congr fun v _ ↦ congrArg _ ?_
    simp only [← range_comp, Function.comp_def]
  have hfg : (invariants (ρ.comp (K : Subgroup G).subtype)).FG :=
    h ▸ Submodule.fg_biSup s _ fun v _ ↦ Module.Finite.iff_fg.1
      (hfin (ρ.asModuleEquiv v))
  exact Module.Finite.iff_fg.2 hfg

omit [SeparatelyContinuousMul G] in
/-- It suffices to check finite dimension on compact open subgroups of invertible pro-order
when these form a neighbourhood basis of the identity. -/
private theorem isAdmissible_of_finiteDimensional_invariants [IsSmooth ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G)
    (hfin : ∀ (K : OpenSubgroup G) [CompactSpace K], TauCeti.HasUnitProOrder k K →
      FiniteDimensional k (invariants (ρ.comp (K : Subgroup G).subtype))) : IsAdmissible ρ := by
  refine .of_forall_le (p := fun K : OpenSubgroup G ↦
    IsCompact (K : Set G) ∧ TauCeti.HasUnitProOrder k K) (U := fun K ↦ K) (fun U _ ↦ ?_) ?_
  · obtain ⟨K, hKc, hK, hKU⟩ := hG.exists_openSubgroup_subset U.mem_nhds_one
    exact ⟨K, ⟨hKc, hK⟩, hKU⟩
  · rintro K ⟨hKc, hK⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have := hfin K hK
    infer_instance

namespace HasCompactMatrixCoefficients

/-- **The averaged orbit of a vector of a compact representation spans a finite-dimensional
space.** For a compact open subgroup `K` of invertible pro-order, the vectors `e_K (ρ(g) v)`,
`g ∈ G`, span a finite-dimensional subspace of `V^K`. -/
theorem finiteDimensional_span_smoothAverage [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  refine finiteDimensional_span_smoothAverage_of_support K hK v fun l hl ↦ ?_
  have hc := hasCompactSupport_matrixCoefficient hl v
  exact ⟨(fun g ↦ ρ g v) '' tsupport (ρ.matrixCoefficient l v),
    (ρ.isLocallyConstant_orbit v).finite_image_of_isCompact hc.isCompact,
    fun g hg ↦ Submodule.subset_span (mem_image_of_mem _ (subset_closure hg))⟩

/-- For a compact representation and a compact open subgroup `K` of invertible pro-order, the
function `g ↦ e_K (ρ(g) v)` is compactly supported. -/
theorem hasCompactSupport_smoothAverage [HasCompactMatrixCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) := by
  set φ : G → V := fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)
  have : FiniteDimensional k (Submodule.span k (range φ)) :=
    finiteDimensional_span_smoothAverage K hK v
  -- `φ` vanishes where the finitely many coordinates of `φ` in a basis of its span vanish, and
  -- each coordinate is a matrix coefficient.
  let b := finBasis k (Submodule.span k (range φ))
  choose l hl using fun i ↦ (b.coord i).exists_extend
  have hc (i) := hasCompactSupport_matrixCoefficient
    (ρ.comp_smoothAverage_mem_smoothVectors_dual K hK (l i)) v
  refine .intro' (isCompact_iUnion fun i ↦ (hc i).isCompact)
    (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _) fun g hg ↦ ?_
  have hφg : φ g ∈ Submodule.span k (range φ) := Submodule.subset_span (mem_range_self g)
  suffices h : (⟨φ g, hφg⟩ : Submodule.span k (range φ)) = 0 from congrArg Subtype.val h
  refine b.ext_elem fun i ↦ ?_
  have hi := image_eq_zero_of_notMem_tsupport fun h ↦ hg (mem_iUnion.2 ⟨i, h⟩)
  rw [matrixCoefficient_apply, LinearMap.comp_apply] at hi
  rw [map_zero, zero_apply, ← b.coord_apply, ← hl i]
  exact hi

/-- **The vectors of a finitely generated compact representation fixed by `K` form a
finite-dimensional space**, for a compact open subgroup `K` of invertible pro-order. -/
theorem finiteDimensional_invariants [HasCompactMatrixCoefficients ρ]
    [Module.Finite k[G] ρ.asModule] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K) :
    FiniteDimensional k (invariants (ρ.comp (K : Subgroup G).subtype)) := by
  exact finiteDimensional_invariants_of_span_smoothAverage K hK
    (finiteDimensional_span_smoothAverage K hK)

/-- **Finitely generated compact representations are admissible**, over a field in which the
compact open subgroups of `G` of invertible pro-order form a neighbourhood basis of `1`. This
applies to every irreducible compact representation. -/
theorem isAdmissible [HasCompactMatrixCoefficients ρ] [Module.Finite k[G] ρ.asModule]
    (hG : TauCeti.HasCofinalUnitProOrder k G) : IsAdmissible ρ := by
  exact isAdmissible_of_finiteDimensional_invariants hG fun K _ hK ↦
    finiteDimensional_invariants K hK

end HasCompactMatrixCoefficients

namespace HasCompactMatrixCoefficientsModCenter

variable [HasCompactMatrixCoefficientsModCenter ρ]

/-- If the centre acts by scalars on a representation compact modulo the centre, each
orbit spans a finite-dimensional space after averaging over a compact open subgroup of
invertible pro-order. -/
theorem finiteDimensional_span_smoothAverage_of_scalar
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w)
    (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  refine finiteDimensional_span_smoothAverage_of_support K hK v fun l hl ↦ ?_
  have hc := isCompact_closure_image_support_matrixCoefficient hl v
  let q : G → G ⧸ Subgroup.center G := QuotientGroup.mk
  -- The images of the open fibres of the orbit map cover the central quotient.
  let U := fun w : V ↦ q '' {g | ρ g v = w}
  have ho : ∀ w, IsOpen (U w) := fun w ↦
    QuotientGroup.isOpenMap_coe _ ((ρ.isLocallyConstant_orbit v).isOpen_fiber w)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U ho fun x _ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.2 ⟨ρ g v, g, rfl, rfl⟩
  refine ⟨t, t.finite_toSet, fun g hg ↦ ?_⟩
  obtain ⟨w, hw, y, hy, he⟩ := mem_iUnion₂.1 (ht (subset_closure (mem_image_of_mem q hg)))
  obtain ⟨c, h⟩ := hz (y⁻¹ * g) (QuotientGroup.eq.1 he)
  have heq : ρ g v = c • w := calc
    _ = ρ y (ρ (y⁻¹ * g) v) := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    _ = c • w := by rw [h, map_smul, (hy : ρ y v = w)]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hw)

/-- A finitely generated representation compact modulo the centre with scalar central action
is admissible if compact open subgroups of invertible pro-order form a basis at the identity. -/
theorem isAdmissible_of_scalar [Module.Finite k[G] ρ.asModule]
    (hG : TauCeti.HasCofinalUnitProOrder k G)
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w) : IsAdmissible ρ := by
  refine isAdmissible_of_finiteDimensional_invariants hG fun K _ hK ↦ ?_
  exact finiteDimensional_invariants_of_span_smoothAverage K hK
    (finiteDimensional_span_smoothAverage_of_scalar hz K hK)

/-- An irreducible representation compact modulo the centre over an uncountable algebraically
closed field is admissible if every open subgroup has countable index and compact open
subgroups of invertible pro-order form a basis at the identity. -/
theorem isAdmissible_of_isIrreducible [IsAlgClosed k] [Uncountable k] [ρ.IsIrreducible]
    (hG : TauCeti.HasCofinalUnitProOrder k G)
    (hcount : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    IsAdmissible ρ := by
  obtain ⟨ω, ⟨_, hω⟩, _⟩ :=
    IsIrreducible.existsUnique_centralCharacter_of_isSmooth (ρ := ρ) hcount
  exact isAdmissible_of_scalar hG fun z hz ↦ ⟨↑(ω ⟨z, hz⟩), hω ⟨z, hz⟩⟩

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

/-- **Compactness in terms of averages.** Suppose that the compact open subgroups of `G` of
invertible pro-order in the field `k` form a neighbourhood basis of `1`. A smooth representation is
compact if and only if the function `g ↦ e_K (ρ(g) v)` is compactly supported for every vector
`v` and every such subgroup `K`, with averaging projector `e_K`. -/
theorem hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage [IsSmooth ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactMatrixCoefficients ρ ↔
      ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V),
        HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) :=
  ⟨fun _ K _ hK v ↦ HasCompactMatrixCoefficients.hasCompactSupport_smoothAverage K hK v,
    fun h ↦ .of_hasCompactSupport_smoothAverage hG h⟩

end Field

section Dual

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **The smooth dual of an admissible compact representation is compact**, over a field in which
the compact open subgroups of `G` of invertible pro-order form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficients.smoothDual [HasCompactMatrixCoefficients ρ] [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactMatrixCoefficients (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual where
  hasCompactSupport_matrixCoefficient {b} hb f := by
    have := hG.isTopologicalGroup
    -- The smooth linear form `b` is the evaluation at a vector `v`.
    obtain ⟨v, hv⟩ := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 ‹_›).2 ⟨b, hb⟩
    have hb' : b = (ρ.smoothDualEval v : Dual k _) := (congrArg Subtype.val hv).symm
    have he : ρ.smoothDual.matrixCoefficient b f =
        ρ.matrixCoefficient (f : Dual k V) v ∘ Homeomorph.inv G := funext fun g ↦ by
      simp [matrixCoefficient_apply, hb', Dual.transpose_apply]
    rw [he]
    exact (hasCompactSupport_matrixCoefficient f.property v).comp_homeomorph (Homeomorph.inv G)

end Dual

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
  have hφ : IsLocallyConstant fun g : G ↦ ((g⁻¹ : G) : G ⧸ (K : Subgroup G)) :=
    K.isLocallyConstant_of_forall_mul_eq fun u hu g ↦ by
      simpa only [mul_inv_rev] using QuotientGroup.mk_mul_of_mem g⁻¹ (K.toSubgroup.inv_mem hu)
  refine (hφ.finite_image_of_isCompact hc).subset fun x hx ↦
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
