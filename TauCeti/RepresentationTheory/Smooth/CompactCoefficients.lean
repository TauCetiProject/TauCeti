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
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Smooth representations with compactly supported matrix coefficients

Let `ρ` be a smooth representation of a topological group `G` on `V`. The *matrix coefficient* of a
linear form `l` and a vector `v` is the function `g ↦ l (ρ(g) v)` on `G`
(`Representation.matrixCoefficient`); replacing `g` by `g⁻¹` does not affect any of the conditions
below. The representation is *compact* (`Representation.HasCompactCoefficients`) when the matrix
coefficients of all smooth linear forms are compactly supported, and *compact modulo the centre*
(`Representation.HasCompactCoefficientsModCenter`) when the support of every such coefficient has
relatively compact image in `G ⧸ Z(G)`. The second is the condition satisfied by the cuspidal
representations of a reductive `p`-adic group; it is weaker, since every smooth representation of a
commutative group is compact modulo the centre, while a nonzero trivial representation is compact
only when `G` is compact.

Suppose that the compact open subgroups of `G` whose pro-order is invertible in the coefficient
field `k` form a neighbourhood basis of `1`; this holds for every locally profinite group when `k`
has characteristic zero. Let `e_K` be the averaging projector onto the vectors fixed by such a
subgroup `K`. Then `ρ` is compact exactly when all the functions `g ↦ e_K (ρ(g) v)` are compactly
supported. For a compact representation the values of each of these functions span a
finite-dimensional space. As `V^K = e_K V`, a finitely generated compact representation is therefore
admissible.

## Main definitions

* `Representation.HasCompactCoefficients`: smooth with compactly supported matrix coefficients.
* `Representation.HasCompactCoefficientsModCenter`: smooth with matrix coefficients supported in
  sets that are relatively compact modulo the centre.

## Main results

* `Representation.hasCompactCoefficients_iff_hasCompactSupport_smoothAverage`: the description by
  the functions `g ↦ e_K (ρ(g) v)`.
* `Representation.HasCompactCoefficients.finiteDimensional_span_smoothAverage`: the values of
  `g ↦ e_K (ρ(g) v)` span a finite-dimensional space.
* `Representation.HasCompactCoefficients.isAdmissible`: a finitely generated compact representation
  is admissible.
* `Representation.HasCompactCoefficients.of_surjective`,
  `Representation.HasCompactCoefficients.of_injective`: quotients and subrepresentations of compact
  representations are compact.
* `Representation.hasCompactCoefficients_iff_compactSpace_of_isTrivial`: a nonzero trivial
  representation is compact exactly when the group is compact.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, Definition 12 and Proposition 11, pp. 22–26.
-/

public section

open Function Module Set
open scoped MonoidAlgebra

namespace Representation

section MatrixCoefficient

variable {A G V W : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] (ρ : Representation A G V) {σ : Representation A G W}

variable {ρ} in
/-- The matrix coefficients of a quotient are matrix coefficients of the representation. -/
theorem IntertwiningMap.matrixCoefficient_apply_right (f : ρ.IntertwiningMap σ) (l : Dual A W)
    (v : V) :
    σ.matrixCoefficient l (f v) = ρ.matrixCoefficient (f.dualMap l) v :=
  funext fun g ↦ by
    rw [matrixCoefficient_apply, matrixCoefficient_apply, f.dualMap_apply_apply, f.isIntertwining]

/-- The matrix coefficients of a smooth representation are locally constant. -/
theorem isLocallyConstant_matrixCoefficient [TopologicalSpace G]
    [ContinuousConstSMul G G] [IsSmooth ρ] (l : Dual A V) (v : V) :
    IsLocallyConstant (ρ.matrixCoefficient l v) :=
  (funext (ρ.matrixCoefficient_apply l v) : ρ.matrixCoefficient l v = _) ▸
    (ρ.isLocallyConstant_orbit v).comp l

end MatrixCoefficient

section Defs

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

/-- A smooth representation is *compact* when the matrix coefficients `g ↦ l (ρ(g) v)` of all
smooth linear forms `l` and all vectors `v` are compactly supported. -/
class HasCompactCoefficients : Prop extends IsSmooth ρ where
  hasCompactSupport_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    HasCompactSupport (ρ.matrixCoefficient l v)

/-- A smooth representation is *compact modulo the centre* when the support of the matrix
coefficient of every smooth linear form `l` and every vector `v` has relatively compact image in
`G ⧸ Z(G)`. -/
class HasCompactCoefficientsModCenter : Prop extends IsSmooth ρ where
  isCompact_closure_image_support_matrixCoefficient {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) : IsCompact (closure
      ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' support (ρ.matrixCoefficient l v)))

theorem hasCompactCoefficients_iff :
    HasCompactCoefficients ρ ↔
      IsSmooth ρ ∧ ∀ l ∈ ρ.dual.smoothVectors, ∀ v, HasCompactSupport (ρ.matrixCoefficient l v) :=
  ⟨fun h ↦ ⟨h.toIsSmooth, fun _ ↦ h.hasCompactSupport_matrixCoefficient⟩,
    fun ⟨_, h⟩ ↦ ⟨fun hl ↦ h _ hl⟩⟩

theorem hasCompactCoefficientsModCenter_iff :
    HasCompactCoefficientsModCenter ρ ↔
      IsSmooth ρ ∧ ∀ l ∈ ρ.dual.smoothVectors, ∀ v, IsCompact (closure
        ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' support (ρ.matrixCoefficient l v))) :=
  ⟨fun h ↦ ⟨h.toIsSmooth, fun _ ↦ h.isCompact_closure_image_support_matrixCoefficient⟩,
    fun ⟨_, h⟩ ↦ ⟨fun hl ↦ h _ hl⟩⟩

/-- Every smooth representation of a compact group, for instance of a finite group, is compact. -/
instance HasCompactCoefficients.of_compactSpace [CompactSpace G] [IsSmooth ρ] :
    HasCompactCoefficients ρ :=
  ⟨fun _ _ ↦ .of_compactSpace _⟩

/-- The zero representation is compact. -/
instance HasCompactCoefficients.of_subsingleton [Subsingleton V] : HasCompactCoefficients ρ :=
  ⟨fun {l} _ v ↦ by
    have h : ρ.matrixCoefficient l v = 0 := funext fun g ↦ by
      rw [Subsingleton.elim v 0, matrixCoefficient_zero_right, Pi.zero_apply]
    exact h ▸ HasCompactSupport.zero⟩

/-- A smooth representation of a group with compact central quotient, for instance of a commutative
group, is compact modulo the centre. -/
instance HasCompactCoefficientsModCenter.of_compactSpace_quotient_center
    [CompactSpace (G ⧸ Subgroup.center G)] [IsSmooth ρ] : HasCompactCoefficientsModCenter ρ :=
  ⟨fun _ _ ↦ isClosed_closure.isCompact⟩

/-- Every smooth representation of a commutative group is compact modulo the centre. -/
instance HasCompactCoefficientsModCenter.of_commGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] :
    HasCompactCoefficientsModCenter ρ :=
  have : Subsingleton (G ⧸ Subgroup.center G) :=
    QuotientGroup.subsingleton_iff.2 (CommGroup.center_eq_top (G := G))
  inferInstance

end Defs

section ModCenter

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] (ρ : Representation A G V)

/-- A compact representation is compact modulo the centre. -/
instance HasCompactCoefficients.hasCompactCoefficientsModCenter [HasCompactCoefficients ρ] :
    HasCompactCoefficientsModCenter ρ :=
  ⟨fun hl v ↦ ((HasCompactCoefficients.hasCompactSupport_matrixCoefficient hl v).isCompact.image
    QuotientGroup.continuous_mk).closure_of_subset (image_mono subset_closure)⟩

end ModCenter

section Quotient

variable {A G V W : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- A quotient of a compact representation is compact. -/
theorem HasCompactCoefficients.of_surjective [HasCompactCoefficients ρ] (f : ρ.IntertwiningMap σ)
    (hf : Surjective f) : HasCompactCoefficients σ where
  toIsSmooth := .of_surjective f hf
  hasCompactSupport_matrixCoefficient hl w := by
    obtain ⟨v, rfl⟩ := hf w
    rw [f.matrixCoefficient_apply_right]
    exact hasCompactSupport_matrixCoefficient (f.dualMap_mem_smoothVectors hl) v

/-- Compactness is invariant under equivalence of representations. -/
theorem Equiv.hasCompactCoefficients_iff (e : ρ.Equiv σ) :
    HasCompactCoefficients ρ ↔ HasCompactCoefficients σ :=
  ⟨fun _ ↦ .of_surjective e.toIntertwiningMap e.surjective,
    fun _ ↦ .of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- The direct sum of two compact representations is compact. -/
instance HasCompactCoefficients.prod [HasCompactCoefficients ρ] [HasCompactCoefficients σ] :
    HasCompactCoefficients (ρ.prod σ) where
  hasCompactSupport_matrixCoefficient {l} hl x := by
    have h : (ρ.prod σ).matrixCoefficient l x =
        ρ.matrixCoefficient (l ∘ₗ .inl A V W) x.1 + σ.matrixCoefficient (l ∘ₗ .inr A V W) x.2 :=
      funext fun g ↦ by simp [matrixCoefficient_apply, ← map_add]
    rw [h]
    rw [mem_smoothVectors_iff] at hl
    refine (hasCompactSupport_matrixCoefficient (mem_smoothVectors_iff.2 <|
      Subgroup.isOpen_mono (fun g hg ↦ ?_) hl) _).add (hasCompactSupport_matrixCoefficient
        (mem_smoothVectors_iff.2 <| Subgroup.isOpen_mono (fun g hg ↦ ?_) hl) _)
    all_goals
      refine mem_stabilizer.2 (LinearMap.ext fun y ↦ ?_)
    · simpa [dual_apply, Dual.transpose_apply] using
        LinearMap.congr_fun (mem_stabilizer.1 hg) (y, 0)
    · simpa [dual_apply, Dual.transpose_apply] using
        LinearMap.congr_fun (mem_stabilizer.1 hg) (0, y)

end Quotient

section Average

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]

/-- A linear form composed with the averaging projector of an open subgroup is smooth. -/
theorem comp_smoothAverage_mem_smoothVectors_dual (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder A K) (l : Dual A V) :
    l ∘ₗ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK ∈ ρ.dual.smoothVectors :=
  mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦ mem_stabilizer.2 <|
    LinearMap.ext fun v ↦ by
      rw [dual_apply, Dual.transpose_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      exact congrArg l (smoothAverage_apply_apply (ρ.comp (K : Subgroup G).subtype) hK
        ⟨k⁻¹, inv_mem hk⟩ v)⟩

variable {ρ} in
/-- If all the functions `g ↦ e_K (ρ(g) v)` are compactly supported, then the representation is
compact. -/
theorem HasCompactCoefficients.of_hasCompactSupport_smoothAverage
    (hG : TauCeti.HasCofinalUnitProOrder A G)
    (h : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K) (v : V),
      HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)) :
    HasCompactCoefficients ρ where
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

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

namespace HasCompactCoefficients

/-- **The averaged orbit of a vector of a compact representation spans a finite-dimensional
space.** For a compact open subgroup `K` of invertible pro-order, the vectors `e_K (ρ(g) v)`,
`g ∈ G`, span a finite-dimensional subspace of `V^K`. -/
theorem finiteDimensional_span_smoothAverage [HasCompactCoefficients ρ] (K : OpenSubgroup G)
    [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    FiniteDimensional k (Submodule.span k
      (range fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  set φ : G → V := fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)
  have hφ : IsLocallyConstant φ :=
    (ρ.isLocallyConstant_orbit v).comp _
  -- Take a basis `b` of the span consisting of values of `φ`, and a linear form `l` equal to `1`
  -- on `b`. The coefficient of `l ∘ e_K` is nonzero wherever `φ` takes a value in `b`.
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent k (range φ)
  obtain ⟨l, hl⟩ := ((Basis.span hli).constr k fun _ ↦ (1 : k)).exists_extend
  have hl1 (x : V) (hx : x ∈ range ((↑) : b → V)) : l x = 1 := by
    obtain ⟨i, rfl⟩ := hx
    have h := (Basis.span hli).constr_basis k (fun _ ↦ (1 : k)) i
    rwa [← hl, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at h
  have hc := hasCompactSupport_matrixCoefficient
    (ρ.comp_smoothAverage_mem_smoothVectors_dual K hK l) v
  -- So `b` consists of values of `φ` on a compact set, and is finite.
  have hbfin : b.Finite := by
    refine (hφ.finite_image_of_isCompact hc.isCompact).subset fun x hx ↦ ?_
    obtain ⟨g, rfl⟩ := hb hx
    refine mem_image_of_mem φ (subset_closure ?_)
    rw [mem_support, matrixCoefficient_apply, LinearMap.comp_apply]
    exact (hl1 _ ⟨⟨_, hx⟩, rfl⟩).trans_ne one_ne_zero
  rw [← hspan]
  exact FiniteDimensional.span_of_finite k hbfin

/-- For a compact representation and a compact open subgroup `K` of invertible pro-order, the
function `g ↦ e_K (ρ(g) v)` is compactly supported. -/
theorem hasCompactSupport_smoothAverage [HasCompactCoefficients ρ] (K : OpenSubgroup G)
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

/-- **Finitely generated compact representations are admissible**, over a field in which the
compact open subgroups of `G` of invertible pro-order form a neighbourhood basis of `1`. -/
theorem isAdmissible [HasCompactCoefficients ρ] [Module.Finite k[G] ρ.asModule]
    (hG : TauCeti.HasCofinalUnitProOrder k G) : IsAdmissible ρ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[G]) (M := ρ.asModule)
  refine .of_forall_le (p := fun K : OpenSubgroup G ↦
    IsCompact (K : Set G) ∧ TauCeti.HasUnitProOrder k K) (U := fun K ↦ K) (fun U _ ↦ ?_) ?_
  · obtain ⟨K, hKc, hK, hKU⟩ := hG.exists_openSubgroup_subset U.mem_nhds_one
    exact ⟨K, ⟨hKc, hK⟩, hKU⟩
  · rintro K ⟨hKc, hK⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    -- `V` is spanned by the translates of the generators, so `V^K = e_K V` is spanned by the
    -- averages of these translates.
    have h : invariants (ρ.comp (K : Subgroup G).subtype) = ⨆ v ∈ s, Submodule.span k (range
        fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK
          (ρ g (ρ.asModuleEquiv v))) := by
      rw [← range_smoothAverage (ρ.comp (K : Subgroup G).subtype) hK, LinearMap.range_eq_map,
        ← ρ.span_iUnion_range_apply_eq_top hs, Submodule.map_span, image_iUnion₂,
        Submodule.span_iUnion₂]
      refine biSup_congr fun v _ ↦ congrArg _ ?_
      rw [← range_comp]
      rfl
    have hfg : (invariants (ρ.comp (K : Subgroup G).subtype)).FG :=
      h ▸ Submodule.fg_biSup s _ fun v _ ↦ Module.Finite.iff_fg.1
        (finiteDimensional_span_smoothAverage K hK (ρ.asModuleEquiv v))
    have := Module.Finite.iff_fg.2 hfg
    infer_instance

/-- A representation embedding into a compact one is compact. -/
theorem of_injective [HasCompactCoefficients σ] (hG : TauCeti.HasCofinalUnitProOrder k G)
    (f : ρ.IntertwiningMap σ) (hf : Injective f) : HasCompactCoefficients ρ where
  toIsSmooth := .of_injective f hf
  hasCompactSupport_matrixCoefficient {l} hl v := by
    -- `l` extends to a smooth linear form on the larger representation.
    obtain ⟨m, hm⟩ := f.smoothDualMap_surjective_of_injective hf hG ⟨l, hl⟩
    have hm' : f.dualMap m.val = l := LinearMap.ext fun w ↦ by
      simpa using LinearMap.congr_fun (congrArg Subtype.val hm) w
    rw [← hm', ← f.matrixCoefficient_apply_right]
    exact hasCompactSupport_matrixCoefficient m.property (f v)

end HasCompactCoefficients

/-- **Compactness in terms of averages.** Suppose that the compact open subgroups of `G` of
invertible pro-order in the field `k` form a neighbourhood basis of `1`. A smooth representation is
compact if and only if the function `g ↦ e_K (ρ(g) v)` is compactly supported for every vector
`v` and every such subgroup `K`, with averaging projector `e_K`. -/
theorem hasCompactCoefficients_iff_hasCompactSupport_smoothAverage [IsSmooth ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactCoefficients ρ ↔
      ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V),
        HasCompactSupport fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v) :=
  ⟨fun _ K _ hK v ↦ HasCompactCoefficients.hasCompactSupport_smoothAverage K hK v,
    fun h ↦ .of_hasCompactSupport_smoothAverage hG h⟩

omit [IsTopologicalGroup G] in
/-- **A nonzero trivial representation is compact exactly when the group is compact**: its nonzero
matrix coefficients are nonzero constants. -/
theorem hasCompactCoefficients_iff_compactSpace_of_isTrivial [SeparatelyContinuousMul G]
    [Nontrivial V] [ρ.IsTrivial] : HasCompactCoefficients ρ ↔ CompactSpace G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hv
  have hls : l ∈ ρ.dual.smoothVectors := by
    rw [smoothVectors_dual_eq_top_of_isTrivial]
    exact Submodule.mem_top
  have hsupp : support (ρ.matrixCoefficient l v) = univ :=
    eq_univ_of_forall fun g ↦ by rwa [mem_support, matrixCoefficient_apply, isTrivial_apply]
  have hc := (HasCompactCoefficients.hasCompactSupport_matrixCoefficient hls v).isCompact
  rw [tsupport, hsupp, closure_univ] at hc
  exact ⟨hc⟩

end Field

end Representation
