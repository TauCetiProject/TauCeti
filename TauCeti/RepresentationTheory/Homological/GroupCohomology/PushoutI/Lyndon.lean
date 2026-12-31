/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PushoutI
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tree
public import TauCeti.RepresentationTheory.Rep.Permutation.Amalgam
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.PushoutI.Basic

/-!
# The Lyndon sequence of an amalgamated product

Let injective homomorphisms `φ b : H →* K b` and homomorphisms `j b : K b →* G`, for `b : Bool`,
present a group `G` as the amalgamated product `K false ∗_H K true`: the `j b` agree on `H`, and the
homomorphism `Monoid.PushoutI.lift j` from the amalgam to `G` is bijective. For every representation
`M` of `G` over a commutative ring we construct the long exact sequence
$$0 → H⁰(G, M) → ⋯ → Hⁿ(G, M) → Hⁿ(K₀, M) × Hⁿ(K₁, M) → Hⁿ(H, M) → Hⁿ⁺¹(G, M) → ⋯$$
with `K₀ = K false` and `K₁ = K true`. The first map restricts to the two factors
(`Rep.amalgamRes`), the second is the difference `(x, y) ↦ res x - res y` of the restrictions to `H`
(`Rep.amalgamDiff`), and the third is the connecting map (`Rep.amalgamδ`). All three are natural in
`M`.

The coefficients on `H` are the restriction of `M` through `K false`. The restriction of `M` through
`K true` has the same underlying module, and as the two homomorphisms `H →* G` are equal, the
identity of `M` is an isomorphism between the two; `Rep.amalgamDiff` uses it to compare classes.

The presentation of `G` by homomorphisms, rather than by two subgroups, allows both factors to be
the same group, embedded in `G` in two ways. This happens for the principal congruence subgroups of
`SL₂(ℤ[1/p])`, whose factors are two copies of `Γ(N)`.

The sequence is the cohomology exact sequence `Rep.exact_stabilizerDiff_treeδ` of `G` acting on the
tree of the amalgam, whose chain sequence is exact by
`TauCeti.graphChainSequence_amalgamEndpoint_shortExact`; the stabilizers of the two ends of the
edge `H` are the images of the factors.

## Main definitions

* `Rep.amalgamRes`, `Rep.amalgamDiff`, `Rep.amalgamδ`: the three maps of the sequence.
* `Rep.amalgamEvalBase`: evaluation at the base edge, from the `M`-valued cochains on the edges of
  the graph of the amalgam to `M`.

## Main results

* `Rep.amalgamδ_map_eq_treeδ`: the connecting map is that of the tree of the amalgam, on classes
  pulled back from the stabilizer of the base edge.
* `Rep.exact_amalgamRes_amalgamDiff`, `Rep.exact_amalgamDiff_amalgamδ`,
  `Rep.exact_amalgamδ_amalgamRes`: exactness at the factors, at `H` and at `G`.
* `Rep.exists_map_amalgam_eq_iff`: two classes on the factors come from one class on `G` exactly
  when their restrictions to `H` agree.
* `Rep.amalgamRes_zero_injective`: in degree zero the restriction to the factors is injective, so
  that `H⁰(G, M)` is the kernel of the difference.
* `Rep.amalgamRes_naturality`, `Rep.amalgamDiff_naturality`, `Rep.amalgamδ_naturality`: naturality
  in `M`.
* `Rep.amalgamRes_map`, `Rep.amalgamDiff_map`, `Rep.amalgamδ_map`: the three maps are functorial for
  morphisms of amalgams with compatible coefficient maps.
* `Rep.amalgamδ_map_amalgamEvalBase`, `Rep.map_amalgamEvalBase_surjective`: every class on `H` is
  the evaluation at the base edge of a class of `G` with coefficients in the cochains on the edges,
  and on such an evaluation the connecting map is that of the coefficient sequence of the graph.
* `Rep.amalgamδ_map_amalgamEvalBase_ihomPrecomp`: the same description of the connecting map for
  classes pulled back along a morphism of amalgams.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8, Proposition 13 and the example after it.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), proof of Lemma 9.6.
-/

public section

noncomputable section

open CategoryTheory Monoid _root_.MulAction _root_.Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G H : Type u} {K : Bool → Type u} [CommRing k] [Group G] [Group H] [∀ b, Group (K b)]
  {φ : ∀ b, H →* K b} {j : ∀ b, K b →* G} (M : Rep.{u} k G) (n : ℕ)

/-! ### The restrictions and their difference -/

/-- The restriction `Hⁿ(G, M) → Hⁿ(K false, M) × Hⁿ(K true, M)` along two homomorphisms
`j b : K b →* G`. -/
def _root_.Rep.amalgamRes (j : ∀ b, K b →* G) :
    groupCohomology M n →ₗ[k]
      groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n :=
  (map (j false) (𝟙 _) n).hom.prod (map (j true) (𝟙 _) n).hom

@[simp]
theorem _root_.Rep.amalgamRes_apply (z : groupCohomology M n) :
    M.amalgamRes n j z =
      (map (j false) (𝟙 (res (j false) M)) n z, map (j true) (𝟙 (res (j true) M)) n z) :=
  (rfl)

/-- The difference of restrictions `Hⁿ(K false, M) × Hⁿ(K true, M) → Hⁿ(H, M)`,
`(x, y) ↦ res x - res y`, for homomorphisms `φ b : H →* K b` that become equal in `G`. The
coefficients on `H` are `M` restricted through `K false`; the restriction through `K true` is
identified with them by the identity of `M`. -/
def _root_.Rep.amalgamDiff (hj : (j false).comp (φ false) = (j true).comp (φ true)) :
    groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n →ₗ[k]
      groupCohomology (res (φ false) (res (j false) M)) n :=
  (map (φ false) (𝟙 (res (φ false) (res (j false) M))) n).hom ∘ₗ LinearMap.fst _ _ _ -
    (map (φ true) (Rep.isIntertwiningMap_res_res M hj).toRes n).hom ∘ₗ LinearMap.snd _ _ _

@[simp]
theorem _root_.Rep.amalgamDiff_apply (hj : (j false).comp (φ false) = (j true).comp (φ true))
    (z : groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n) :
    M.amalgamDiff n hj z = map (φ false) (𝟙 (res (φ false) (res (j false) M))) n z.1 -
      map (φ true) (Rep.isIntertwiningMap_res_res M hj).toRes n z.2 :=
  (rfl)

/-! ### Functoriality of the restrictions -/

section Functoriality

variable {G' H' : Type u} {K' : Bool → Type u} [Group G'] [Group H'] [∀ b, Group (K' b)]
  {φ' : ∀ b, H' →* K' b} {j' : ∀ b, K' b →* G'} {M} {M' : Rep.{u} k G'} {f : G' →* G}
  {fK : ∀ b, K' b →* K b} {fH : H' →* H}

/-- **`Rep.amalgamRes` is functorial.** Let `f : G' →* G` and `fK b : K' b →* K b` be compatible
with `j b : K b →* G` and `j' b : K' b →* G'`, let `ψ : Res_f M ⟶ M'` be a coefficient map, and let
`ψK b` be the same linear map, seen as a coefficient map for `fK b`. Then the restrictions to the
factors commute with the maps of the pairs `(f, ψ)` and `(fK b, ψK b)`. -/
theorem _root_.Rep.amalgamRes_map (hjf : ∀ b, (j b).comp (fK b) = f.comp (j' b))
    (ψ : res f M ⟶ M') (ψK : ∀ b, res (fK b) (res (j b) M) ⟶ res (j' b) M')
    (hψK : ∀ b, (ψK b).hom.toLinearMap = ψ.hom.toLinearMap) (z : groupCohomology M n) :
    M'.amalgamRes n j' (map f ψ n z) =
      (map (fK false) (ψK false) n (M.amalgamRes n j z).1,
        map (fK true) (ψK true) n (M.amalgamRes n j z).2) := by
  have h (b : Bool) : map f ψ n ≫ map (j' b) (𝟙 (res (j' b) M')) n =
      map (j b) (𝟙 (res (j b) M)) n ≫ map (fK b) (ψK b) n := by
    rw [← map_comp, ← map_comp]
    -- Composing with a restricted identity does not change the underlying linear map.
    exact map_congr (hjf b).symm (hψK b).symm n
  exact Prod.ext congr(($(h false)).hom z) congr(($(h true)).hom z)

/-- **`Rep.amalgamDiff` is functorial.** Let `fK b : K' b →* K b` and `fH : H' →* H` be compatible
with `φ b : H →* K b` and `φ' b : H' →* K' b`, and let the coefficient maps `ψK b` and `ψH` have the
same underlying linear map. Then the difference of the restrictions to `H` commutes with the maps of
the pairs `(fK b, ψK b)` and `(fH, ψH)`. -/
theorem _root_.Rep.amalgamDiff_map (hj : (j false).comp (φ false) = (j true).comp (φ true))
    (hj' : (j' false).comp (φ' false) = (j' true).comp (φ' true))
    (hφf : ∀ b, (φ b).comp fH = (fK b).comp (φ' b))
    (ψK : ∀ b, res (fK b) (res (j b) M) ⟶ res (j' b) M')
    (ψH : res fH (res (φ false) (res (j false) M)) ⟶ res (φ' false) (res (j' false) M'))
    (hψH : ∀ b, (ψK b).hom.toLinearMap = ψH.hom.toLinearMap)
    (z : groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n) :
    map fH ψH n (M.amalgamDiff n hj z) =
      M'.amalgamDiff n hj'
        (map (fK false) (ψK false) n z.1, map (fK true) (ψK true) n z.2) := by
  have h₀ : map (φ false) (𝟙 (res (φ false) (res (j false) M))) n ≫ map fH ψH n =
      map (fK false) (ψK false) n ≫ map (φ' false) (𝟙 _) n := by
    rw [← map_comp, ← map_comp]
    -- Composing with a restricted identity does not change the underlying linear map.
    exact map_congr (hφf false) (hψH false).symm n
  have h₁ : map (φ true) (Rep.isIntertwiningMap_res_res M hj).toRes n ≫ map fH ψH n =
      map (fK true) (ψK true) n ≫ map (φ' true) (Rep.isIntertwiningMap_res_res M' hj').toRes n := by
    rw [← map_comp, ← map_comp]
    refine map_congr (hφf true) ?_ n
    ext m
    simpa using (LinearMap.congr_fun (hψH true) m).symm
  rw [M.amalgamDiff_apply, M'.amalgamDiff_apply, map_sub]
  exact congrArg₂ (· - ·) congr(($h₀).hom z.1) congr(($h₁).hom z.2)

end Functoriality

/-- `Rep.amalgamRes` is natural in the representation. -/
theorem _root_.Rep.amalgamRes_naturality {M' : Rep.{u} k G} (f : M ⟶ M') (z : groupCohomology M n) :
    (map (MonoidHom.id _) ((resFunctor (j false)).map f) n (M.amalgamRes n j z).1,
      map (MonoidHom.id _) ((resFunctor (j true)).map f) n (M.amalgamRes n j z).2) =
      M'.amalgamRes n j (map (MonoidHom.id G) f n z) :=
  (Rep.amalgamRes_map (M := M) (M' := M') n (f := MonoidHom.id G) (fK := fun b ↦ MonoidHom.id (K b))
    (fun _ ↦ rfl) f (fun b ↦ (resFunctor (j b)).map f) (fun _ ↦ rfl) z).symm

/-- `Rep.amalgamDiff` is natural in the representation. -/
theorem _root_.Rep.amalgamDiff_naturality (hj : (j false).comp (φ false) = (j true).comp (φ true))
    {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n) :
    map (MonoidHom.id H) ((resFunctor (φ false)).map ((resFunctor (j false)).map f)) n
        (M.amalgamDiff n hj z) =
      M'.amalgamDiff n hj (map (MonoidHom.id _) ((resFunctor (j false)).map f) n z.1,
        map (MonoidHom.id _) ((resFunctor (j true)).map f) n z.2) :=
  Rep.amalgamDiff_map (M := M) (M' := M') n (fK := fun b ↦ MonoidHom.id (K b))
    (fH := MonoidHom.id H) hj hj (fun _ ↦ rfl) (fun b ↦ (resFunctor (j b)).map f)
    ((resFunctor (φ false)).map ((resFunctor (j false)).map f)) (fun _ ↦ rfl) z

/-- In degree zero, the restriction to the two factors is injective: the Lyndon sequence starts with
the inclusion of the invariants of `G` in those of the factors. -/
theorem _root_.Rep.amalgamRes_zero_injective (j : ∀ b, K b →* G) :
    Function.Injective (M.amalgamRes 0 j) := fun _ _ h ↦
  map_zero_injective (φ := 𝟙 (res (j false) M)) _ Function.injective_id (congrArg Prod.fst h)

section Transport

/-! ### The factors as stabilizers in the tree of the amalgam -/

variable {c : H →* G} (hjc : ∀ b, (j b).comp (φ b) = c)

variable (j) in
/-- The base coset of `K b`, as a vertex of the graph of the amalgam. -/
private def vertexRep (b : ULift.{u} Bool) : Σ b, G ⧸ (j b).range := ⟨b.down, (1 : G)⟩

variable (c) in
/-- The base coset of `H`, as an edge of the graph of the amalgam. -/
private def edgeRep (_ : PUnit.{u + 1}) : G ⧸ c.range := (1 : G)

variable (j) in
private theorem stabilizer_vertexRep (b : Bool) :
    stabilizer G (vertexRep j ⟨b⟩) = (j b).range :=
  (TauCeti.MulAction.stabilizer_sigma_mk _ _).trans (stabilizer_quotient _)

include hjc in
private theorem stabilizer_edgeRep (i : PUnit.{u + 1}) :
    stabilizer G (edgeRep c i) = ((j false).comp (φ false)).range :=
  (stabilizer_quotient _).trans (congrArg _ (hjc false).symm)

private theorem amalgamEndpoint_edgeRep (b : Bool) (i : PUnit.{u + 1}) :
    amalgamEndpoint hjc b (edgeRep c i) = vertexRep j ⟨b⟩ :=
  amalgamEndpoint_mk hjc b 1

private theorem vertexRep_bijective : Function.Bijective fun b ↦
    (Quotient.mk'' (vertexRep j b) : orbitRel.Quotient G (Σ b, G ⧸ (j b).range)) := by
  -- The orbits on the disjoint union are those on the two summands, and each summand is one orbit.
  let (b : Bool) : Unique (orbitRel.Quotient G (G ⧸ (j b).range)) :=
    ⟨⟨Quotient.mk'' ((1 : G) : G ⧸ (j b).range)⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e := TauCeti.MulAction.orbitRelQuotientSigmaEquiv (G := G) (Y := fun b ↦ G ⧸ (j b).range)
  have he : e.symm ∘ (Equiv.sigmaUnique Bool _).symm ∘ Equiv.ulift =
      fun b ↦ Quotient.mk'' (vertexRep j b) :=
    funext fun b ↦ TauCeti.MulAction.orbitRelQuotientSigmaEquiv_symm_mk b.down _
  exact he ▸
    e.symm.bijective.comp ((Equiv.sigmaUnique Bool _).symm.bijective.comp Equiv.ulift.bijective)

private theorem edgeRep_bijective : Function.Bijective fun i ↦
    (Quotient.mk'' (edgeRep c i) : orbitRel.Quotient G (G ⧸ c.range)) :=
  Function.bijective_of_subsingleton' _

/-- A homomorphism whose image is the stabilizer of `x`, as a homomorphism to the stabilizer. -/
private def toStab {S X : Type u} [Group S] [MulAction G X] (f : S →* G) {x : X}
    (hx : stabilizer G x = f.range) : S →* stabilizer G x :=
  (MulEquiv.subgroupCongr hx.symm).toMonoidHom.comp f.rangeRestrict

private theorem subtype_comp_toStab {S X : Type u} [Group S] [MulAction G X] {f : S →* G} {x : X}
    (hx : stabilizer G x = f.range) : (stabilizer G x).subtype.comp (toStab f hx) = f := by
  ext s
  simp [toStab]

private theorem toStab_bijective {S X : Type u} [Group S] [MulAction G X] {f : S →* G} {x : X}
    (hx : stabilizer G x = f.range) (hf : Function.Injective f) :
    Function.Bijective (toStab f hx) :=
  (MulEquiv.subgroupCongr hx.symm).bijective.comp
    ⟨f.rangeRestrict_injective_iff.2 hf, f.rangeRestrict_surjective⟩

/-- Pullback of cohomology classes from the stabilizer of `x` along a homomorphism `f` whose image
is this stabilizer.

The coefficient map `𝟙 (res f M)` is read as a morphism from
`res (toStab f hx) (res (stabilizer G x).subtype M)`. The two representations of `S` are
definitionally equal: both are the module `M` on which `s` acts as `f s`, as restriction composes
the action with the homomorphism and `toStab f hx s` has the value `f s`. In the same way
`res ((j false).comp (φ false)) M`, the target of `stabRes` for the base edge, is definitionally
`res (φ false) (res (j false) M)`, the coefficients of `Rep.amalgamDiff`; `edgeMap` and the lemmas
about it use this.

Restriction does not change the underlying linear map of a morphism, and the composite of morphisms
has the composite linear map. So a composite of the restriction of an identity with a morphism `ψ`
has, definitionally, the linear map of `ψ`; `map_subtype_comp_stabRes` and
`map_inclusion_comp_stabRes` use this. (`simp` does not apply, as the identities are between
representations that are only definitionally equal.) -/
private def stabRes {S X : Type u} [Group S] [MulAction G X] (f : S →* G) {x : X}
    (hx : stabilizer G x = f.range) :
    groupCohomology (res (stabilizer G x).subtype M) n ⟶ groupCohomology (res f M) n :=
  map (A := res (stabilizer G x).subtype M) (B := res f M) (toStab f hx) (𝟙 (res f M)) n

section
variable {S T X Y : Type u} [Group S] [Group T] [MulAction G X] [MulAction G Y] {f : S →* G}
    {g : T →* G} {x : X} {y : Y}
    (hx : stabilizer G x = f.range) (hy : stabilizer G y = g.range)

private theorem stabRes_bijective (hf : Function.Injective f) :
    Function.Bijective (stabRes M n f hx) :=
  map_bijective (A := res (stabilizer G x).subtype M) (B := res f M) (φ := 𝟙 (res f M))
    (toStab_bijective hx hf) Function.bijective_id n

private theorem map_subtype_comp_stabRes :
    map (stabilizer G x).subtype (𝟙 (res (stabilizer G x).subtype M)) n ≫ stabRes M n f hx =
      map f (𝟙 (res f M)) n :=
  (map_comp (A := M) (B := res (stabilizer G x).subtype M) (C := res f M) (stabilizer G x).subtype
    (toStab f hx) (𝟙 _) (𝟙 (res f M)) n).symm.trans <|
    map_congr (subtype_comp_toStab hx) rfl n

private theorem map_inclusion_comp_stabRes (hxy : stabilizer G x ≤ stabilizer G y) {θ : S →* T}
    (hθ : g.comp θ = f) (ψ : res θ (res g M) ⟶ res f M)
    (hψ : ψ.hom.toLinearMap = LinearMap.id) :
    map (Subgroup.inclusion hxy) (𝟙 (res (stabilizer G x).subtype M)) n ≫ stabRes M n f hx =
      stabRes M n g hy ≫ map θ ψ n := by
  refine (map_comp (A := res (stabilizer G y).subtype M) (B := res (stabilizer G x).subtype M)
    (C := res f M) (Subgroup.inclusion hxy) (toStab f hx) (𝟙 _) (𝟙 (res f M)) n).symm.trans <|
    Eq.trans (map_congr ?_ ?_ n) (map_comp (A := res (stabilizer G y).subtype M) (B := res g M)
      (C := res f M) (toStab g hy) θ (𝟙 (res g M)) ψ n)
  · exact MonoidHom.ext fun s ↦ Subtype.ext (DFunLike.congr_fun hθ s).symm
  · exact hψ.symm
end

variable (j) in
/-- Pullback from the stabilizer of the base coset of `K b` to `K b`. -/
private def vertexComp (b : Bool) : (∀ b : ULift.{u} Bool,
      groupCohomology (res (stabilizer G (vertexRep j b)).subtype M) n) →ₗ[k]
    groupCohomology (res (j b) M) n :=
  (stabRes M n (x := vertexRep j ⟨b⟩) (j b) (stabilizer_vertexRep j b)).hom ∘ₗ
    LinearMap.proj (φ := fun b : ULift.{u} Bool ↦
      groupCohomology (res (stabilizer G (vertexRep j b)).subtype M) n) ⟨b⟩

variable (j) in
/-- Pullback from the stabilizers of the two base cosets to the two factors. -/
private def vertexMap : (∀ b : ULift.{u} Bool,
      groupCohomology (res (stabilizer G (vertexRep j b)).subtype M) n) →ₗ[k]
    groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n :=
  (vertexComp j M n false).prod (vertexComp j M n true)

private theorem vertexMap_bijective (h : ∀ b, Function.Injective (j b)) :
    Function.Bijective (vertexMap j M n) := by
  have hb (b : Bool) := stabRes_bijective M n (stabilizer_vertexRep j b) (h b)
  constructor
  · intro z z' hz
    funext ⟨b⟩
    cases b
    · exact (hb false).injective (congrArg Prod.fst hz)
    · exact (hb true).injective (congrArg Prod.snd hz)
  · rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := (hb false).surjective x
    obtain ⟨y, rfl⟩ := (hb true).surjective y
    exact ⟨fun ⟨b⟩ ↦ Bool.rec x y b, rfl⟩

/-- Pullback from the stabilizer of the base edge to `H`. -/
private def edgeMap : (∀ i, groupCohomology (res (stabilizer G (edgeRep c i)).subtype M) n) →ₗ[k]
    groupCohomology (res (φ false) (res (j false) M)) n :=
  (stabRes M n ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit)).hom ∘ₗ
    LinearMap.proj PUnit.unit

private theorem _root_.groupCohomology.vertexMap_resStabilizers (z : groupCohomology M n) :
    vertexMap j M n (M.resStabilizers (vertexRep j) n z) = M.amalgamRes n j z := by
  have hb (b : Bool) : vertexComp j M n b (M.resStabilizers (vertexRep j) n z) =
      map (j b) (𝟙 (res (j b) M)) n z :=
    (congrArg (stabRes M n (j b) (stabilizer_vertexRep j b))
      (M.resStabilizers_apply (vertexRep j) n z ⟨b⟩)).trans
        congr(($(map_subtype_comp_stabRes M n (stabilizer_vertexRep j b))).hom z)
  exact Prod.ext (hb false) (hb true)

/-- The difference of restrictions `Rep.stabilizerDiff` from the stabilizers of the two base cosets
to the stabilizer of the base edge. -/
private abbrev baseDiff :=
  M.stabilizerDiff (s := amalgamEndpoint hjc true) (t := amalgamEndpoint hjc false) n
    (e := edgeRep c) (v := vertexRep j) (σ := fun _ ↦ ⟨true⟩) (τ := fun _ ↦ ⟨false⟩)
    (amalgamEndpoint_edgeRep hjc true) (amalgamEndpoint_edgeRep hjc false)

private theorem edgeMap_baseDiff
    (z : ∀ b : ULift.{u} Bool, groupCohomology (res (stabilizer G (vertexRep j b)).subtype M) n) :
    edgeMap M n hjc (baseDiff M n hjc z) =
      M.amalgamDiff n ((hjc false).trans (hjc true).symm) (vertexMap j M n z) := by
  have hf := map_inclusion_comp_stabRes M n (stabilizer_edgeRep hjc PUnit.unit)
    (stabilizer_vertexRep j false) ((amalgamEndpoint hjc false).stabilizer_le_of_apply_eq
      (amalgamEndpoint_edgeRep hjc false _)) (θ := φ false) rfl
    (𝟙 (res (φ false) (res (j false) M))) rfl
  have ht := map_inclusion_comp_stabRes M n (stabilizer_edgeRep hjc PUnit.unit)
    (stabilizer_vertexRep j true) ((amalgamEndpoint hjc true).stabilizer_le_of_apply_eq
      (amalgamEndpoint_edgeRep hjc true _)) (θ := φ true) ((hjc true).trans (hjc false).symm)
    (Rep.isIntertwiningMap_res_res M ((hjc false).trans (hjc true).symm)).toRes
    (Representation.IsIntertwiningMap.toRes_hom_toLinearMap _)
  let R := stabRes M n ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit)
  refine (congrArg R (M.stabilizerDiff_apply n (amalgamEndpoint_edgeRep hjc true)
    (amalgamEndpoint_edgeRep hjc false) z PUnit.unit)).trans ((map_sub R.hom _ _).trans ?_)
  exact congrArg₂ (· - ·) congr(($hf).hom (z ⟨false⟩)) congr(($ht).hom (z ⟨true⟩))

/-- `edgeMap` as an equivalence: the base edge is the only one in the family. -/
private def edgeEquiv (hc : Function.Injective c) :
    (∀ i, groupCohomology (res (stabilizer G (edgeRep c i)).subtype M) n) ≃ₗ[k]
      groupCohomology (res (φ false) (res (j false) M)) n :=
  LinearEquiv.ofBijective (edgeMap M n hjc) <|
    (stabRes_bijective M n (stabilizer_edgeRep hjc PUnit.unit) (hjc false ▸ hc)).comp
      (LinearEquiv.piUnique k _).bijective

/-- `vertexMap` as an equivalence. -/
private def vertexEquiv (hj : ∀ b, Function.Injective (j b)) :
    (∀ b : ULift.{u} Bool, groupCohomology (res (stabilizer G (vertexRep j b)).subtype M) n) ≃ₗ[k]
      groupCohomology (res (j false) M) n × groupCohomology (res (j true) M) n :=
  LinearEquiv.ofBijective _ (vertexMap_bijective M n hj)

/-- Evaluation of the `M`-valued cochains on the edges `G ⧸ c.range` of the graph of an amalgam at
the base edge, `ℓ ↦ ℓ [H]`, as a morphism of representations of `H`. -/
def _root_.Rep.amalgamEvalBase :
    res ((j false).comp (φ false)) ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M) ⟶
      res (φ false) (res (j false) M) :=
  (resFunctor (toStab ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit))).map
    (stabilizerEvalHom (edgeRep c PUnit.unit) M)

@[simp]
theorem _root_.Rep.amalgamEvalBase_hom_apply (ℓ : MonoidAlgebra k (G ⧸ c.range) →ₗ[k] M) :
    (M.amalgamEvalBase hjc).hom ℓ = ℓ (MonoidAlgebra.single ((1 : G) : G ⧸ c.range) 1) :=
  stabilizerEvalHom_hom_apply (edgeRep c PUnit.unit) M ℓ

/-- Evaluation at the base edge is natural in the representation. -/
theorem _root_.Rep.amalgamEvalBase_hom_ihom_map {M' : Rep.{u} k G} (ψ : M ⟶ M')
    (ℓ : MonoidAlgebra k (G ⧸ c.range) →ₗ[k] M) :
    (M'.amalgamEvalBase hjc).hom (((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).map ψ).hom ℓ) =
      ψ.hom ((M.amalgamEvalBase hjc).hom ℓ) := by
  refine (M'.amalgamEvalBase_hom_apply hjc _).trans ?_
  refine (LinearMap.congr_fun
    (Rep.ihom_map_hom_apply (Rep.ofMulAction k G (G ⧸ c.range)) ψ ℓ) _).trans ?_
  exact congrArg ψ.hom (M.amalgamEvalBase_hom_apply hjc ℓ).symm

section Pullback

variable {G' H' : Type u} {K' : Bool → Type u} [Group G'] [Group H'] [∀ b, Group (K' b)]
  {φ' : ∀ b, H' →* K' b} {j' : ∀ b, K' b →* G'} {c' : H' →* G'}
  (hjc' : ∀ b, (j' b).comp (φ' b) = c') {f : G' →* G} (a : (G' ⧸ c'.range) →ₑ[f] G ⧸ c.range)

/-- Evaluation at the base edge is compatible with pullback along a map of edges that is equivariant
along `f : G' →* G` and preserves the base edges. -/
theorem _root_.Rep.amalgamEvalBase_hom_ihomPrecomp
    (ha : a ((1 : G') : G' ⧸ c'.range) = ((1 : G) : G ⧸ c.range))
    (ℓ : MonoidAlgebra k (G ⧸ c.range) →ₗ[k] M) :
    ((res f M).amalgamEvalBase hjc').hom ((f.ihomPrecomp a.toRepRes M).hom ℓ) =
      (M.amalgamEvalBase hjc).hom ℓ :=
  ((res f M).amalgamEvalBase_hom_apply hjc' _).trans <|
    (f.ihomPrecomp_hom_apply a.toRepRes M ℓ _).trans <|
      (congrArg ℓ ((a.toRepRes_hom_single _ 1).trans
        (congrArg (fun x ↦ MonoidAlgebra.single x 1) ha))).trans
          (M.amalgamEvalBase_hom_apply hjc ℓ).symm

private theorem map_comp_map_amalgamEvalBase {M' : Rep.{u} k G'} {fH : H' →* H}
    (hcf : c.comp fH = f.comp c')
    (ha : a ((1 : G') : G' ⧸ c'.range) = ((1 : G) : G ⧸ c.range)) (ψ : res f M ⟶ M')
    (ψH : res fH (res (φ false) (res (j false) M)) ⟶ res (φ' false) (res (j' false) M'))
    (hψH : ψH.hom.toLinearMap = ψ.hom.toLinearMap) :
    map f (f.ihomPrecomp a.toRepRes M ≫
        (Rep.ihom (Rep.ofMulAction k G' (G' ⧸ c'.range))).map ψ) n ≫
        map ((j' false).comp (φ' false)) (M'.amalgamEvalBase hjc') n =
      map ((j false).comp (φ false)) (M.amalgamEvalBase hjc) n ≫ map fH ψH n := by
  have hf : f.comp ((j' false).comp (φ' false)) = ((j false).comp (φ false)).comp fH := by
    rw [hjc, hjc', hcf]
  have hℓ (ℓ : MonoidAlgebra k (G ⧸ c.range) →ₗ[k] M) :
      (M'.amalgamEvalBase hjc').hom (((Rep.ihom (Rep.ofMulAction k G' (G' ⧸ c'.range))).map ψ).hom
        ((f.ihomPrecomp a.toRepRes M).hom ℓ)) = ψH.hom ((M.amalgamEvalBase hjc).hom ℓ) :=
    ((res f M).amalgamEvalBase_hom_ihom_map hjc' ψ _).trans <|
      (congrArg ψ.hom (M.amalgamEvalBase_hom_ihomPrecomp hjc hjc' a ha ℓ)).trans
        (LinearMap.congr_fun hψH _).symm
  rw [← map_comp, ← map_comp]
  -- The linear map of a composite of morphisms, one of them restricted, is the composite.
  exact map_congr hf (LinearMap.ext hℓ) n

end Pullback

private theorem map_stabilizerEvalHom_comp_stabRes :
    map (stabilizer G (edgeRep c PUnit.unit)).subtype
        (stabilizerEvalHom (edgeRep c PUnit.unit) M) n ≫
      stabRes M n ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit) =
        map ((j false).comp (φ false)) (M.amalgamEvalBase hjc) n := by
  refine (map_comp (A := (Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M)
    (B := res (stabilizer G (edgeRep c PUnit.unit)).subtype M)
    (C := res ((j false).comp (φ false)) M) (stabilizer G (edgeRep c PUnit.unit)).subtype
    (toStab ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit))
    (stabilizerEvalHom (edgeRep c PUnit.unit) M) (𝟙 _) n).symm.trans ?_
  -- `stabRes` has the identity as its coefficient map, so both sides have the linear map of the
  -- evaluation at the base edge.
  refine map_congr (subtype_comp_toStab _) ?_ n
  rfl

/-- Shapiro's lemma for the edges, followed by the pullback from the stabilizer of the base edge to
`H`, is the map induced by the evaluation at the base edge. -/
private theorem _root_.groupCohomology.edgeMap_groupCohomologyIhomOfMulActionEquiv
    (w : groupCohomology ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M) n) :
    edgeMap M n hjc (M.groupCohomologyIhomOfMulActionEquiv (edgeRep_bijective (c := c)) n w) =
      map ((j false).comp (φ false)) (M.amalgamEvalBase hjc) n w :=
  (congrArg (stabRes M n ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit))
    (M.groupCohomologyIhomOfMulActionEquiv_apply (edgeRep_bijective (c := c)) n w
      PUnit.unit)).trans congr(($(map_stabilizerEvalHom_comp_stabRes M n hjc)).hom w)

end Transport

section Sequence

/-! ### The exact sequence -/

variable {c : H →* G} {hjc : ∀ b, (j b).comp (φ b) = c} (hφ : ∀ b, Function.Injective (φ b))
  (h : Function.Bijective (PushoutI.lift j c hjc))

include hφ h

/-- The connecting map `Hⁿ(H, M) → Hⁿ⁺¹(G, M)` of the Lyndon sequence of the amalgam
`G = K false ∗_H K true`. -/
def _root_.Rep.amalgamδ :
    groupCohomology (res (φ false) (res (j false) M)) n →ₗ[k] groupCohomology M (n + 1) :=
  M.treeδ n (graphChainSequence_amalgamEndpoint_shortExact hjc k h) (edgeRep_bijective (c := c)) ∘ₗ
    (edgeEquiv M n hjc (PushoutI.base_injective_of_injective_lift hφ h.injective)).symm.toLinearMap

/-- The connecting map of an amalgam is the connecting map `Rep.treeδ` of its tree. Let `θ` be the
homomorphism `c : H →* G` with values in the stabilizer of the base coset of `G ⧸ c.range`, and let
`z` be a class on this stabilizer. Then `Rep.amalgamδ` sends the pullback of `z` along `θ` to the
image of `z` under `Rep.treeδ`. Every class on `H` is such a pullback, as `θ` is an isomorphism. -/
theorem _root_.Rep.amalgamδ_map_eq_treeδ (θ : H →* stabilizer G ((1 : G) : G ⧸ c.range))
    (hθ : (j false).comp (φ false) = (stabilizer G ((1 : G) : G ⧸ c.range)).subtype.comp θ)
    (z : groupCohomology (res (stabilizer G ((1 : G) : G ⧸ c.range)).subtype M) n) :
    M.amalgamδ n hφ h (map θ (Rep.isIntertwiningMap_res_res M hθ).toRes n z) =
      M.treeδ n (graphChainSequence_amalgamEndpoint_shortExact hjc k h)
        (e := fun _ : PUnit.{u + 1} ↦ ((1 : G) : G ⧸ c.range))
        (Function.bijective_of_subsingleton' _) fun _ ↦ z := by
  have hθ' : toStab ((j false).comp (φ false)) (stabilizer_edgeRep hjc PUnit.unit) = θ :=
    MonoidHom.ext fun x ↦ Subtype.ext <|
      (DFunLike.congr_fun (subtype_comp_toStab (stabilizer_edgeRep hjc PUnit.unit)) x).trans
        (DFunLike.congr_fun hθ x)
  have hz : edgeEquiv M n hjc (PushoutI.base_injective_of_injective_lift hφ h.injective)
      (fun _ ↦ z) =
      map θ (Rep.isIntertwiningMap_res_res M hθ).toRes n z :=
    congr(($(map_congr hθ' (Representation.IsIntertwiningMap.toRes_hom_toLinearMap
      (Rep.isIntertwiningMap_res_res M hθ)).symm n)).hom z)
  exact congrArg (M.treeδ n _ _) ((LinearEquiv.symm_apply_eq _).2 hz.symm)

/-- The connecting map of an amalgam, on the evaluation at the base edge of a class `w` of `G` with
coefficients in the cochains on the edges, is the connecting map of the coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` of the graph of the amalgam. Every class on `H` is
such an evaluation, by `Rep.map_amalgamEvalBase_surjective`. -/
theorem _root_.Rep.amalgamδ_map_amalgamEvalBase
    (w : groupCohomology ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M) n) :
    M.amalgamδ n hφ h (map ((j false).comp (φ false)) (M.amalgamEvalBase hjc) n w) =
      δ (graphCoefficientSequence_shortExact k
        (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M) n (n + 1) rfl w := by
  refine (congrArg (M.treeδ n _ _) ((LinearEquiv.symm_apply_eq _).2
    (edgeMap_groupCohomologyIhomOfMulActionEquiv M n hjc w).symm)).trans ?_
  exact (M.treeδ_apply n _ _ _).trans (congrArg _ (LinearEquiv.symm_apply_apply _ w))

omit hφ h in
/-- Every class on `H` is the evaluation at the base edge of a class of `G` with coefficients in
the cochains on the edges: Shapiro's lemma for the transitive action on the edges. -/
theorem _root_.Rep.map_amalgamEvalBase_surjective (hc : Function.Injective c) : Function.Surjective
    (map ((j false).comp (φ false)) (M.amalgamEvalBase hjc) n) := fun z ↦ by
  obtain ⟨w, hw⟩ := ((M.groupCohomologyIhomOfMulActionEquiv (edgeRep_bijective (c := c)) n).trans
    (edgeEquiv M n hjc hc)).surjective z
  exact ⟨w, (edgeMap_groupCohomologyIhomOfMulActionEquiv M n hjc w).symm.trans hw⟩

section Functoriality

variable {G' H' : Type u} {K' : Bool → Type u} [Group G'] [Group H'] [∀ b, Group (K' b)]
  {φ' : ∀ b, H' →* K' b} {j' : ∀ b, K' b →* G'} {c' : H' →* G'}
  {hjc' : ∀ b, (j' b).comp (φ' b) = c'} (hφ' : ∀ b, Function.Injective (φ' b))
  (h' : Function.Bijective (PushoutI.lift j' c' hjc')) {M} {M' : Rep.{u} k G'} {f : G' →* G}
  {fK : ∀ b, K' b →* K b} {fH : H' →* H}

omit hφ in
/-- The connecting map of an amalgam, on classes pulled back from a second amalgam. Let
`f : G' →* G` and `fK b : K' b →* K b` form a morphism of amalgams with the map `a` of edges, let
`ψ : Res_f M ⟶ M'` be a coefficient map, and let `w` be a class of `G'` with coefficients in the
`M`-valued cochains on the edges of the graph of `G`. The connecting map of `G'`, on the evaluation
at the base edge of the pullback of `w` along `a` and `ψ`, is the image under `ψ` of the connecting
map of the coefficient sequence of the graph of `G`, restricted to `G'`. -/
theorem _root_.Rep.amalgamδ_map_amalgamEvalBase_ihomPrecomp
    (hjf : ∀ b, (j b).comp (fK b) = f.comp (j' b)) {a : (G' ⧸ c'.range) →ₑ[f] G ⧸ c.range}
    (ha : ∀ g : G', a (g : G' ⧸ c'.range) = (f g : G ⧸ c.range)) (ψ : res f M ⟶ M')
    (w : groupCohomology (res f ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M)) n) :
    M'.amalgamδ n hφ' h' (map ((j' false).comp (φ' false)) (M'.amalgamEvalBase hjc') n
        (map (MonoidHom.id G') (f.ihomPrecomp a.toRepRes M ≫
          (Rep.ihom (Rep.ofMulAction k G' (G' ⧸ c'.range))).map ψ) n w)) =
      map (MonoidHom.id G') ψ (n + 1) (δ ((Rep.shortExact_res f).2
        (graphCoefficientSequence_shortExact k
          (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M)) n (n + 1) rfl w) := by
  -- The morphism of trees, and the morphism of coefficient sequences that it and `ψ` induce.
  have hab (b : Bool) (e : G' ⧸ c'.range) :=
    (amalgamVertexMap_amalgamEndpoint hjc hjc' hjf ha b e).symm
  let Φ := graphCoefficientSequenceRes f a (amalgamVertexMap f hjf) (hab true) (hab false) M ≫
    graphCoefficientSequenceMap k _ _ ψ
  have hτ₁ : Φ.τ₁ = ψ := (congrArg₂ (· ≫ ·) (graphCoefficientSequenceRes_τ₁ ..)
    (graphCoefficientSequenceMap_τ₁ ..)).trans (Category.id_comp ψ)
  have hτ₃ : Φ.τ₃ = f.ihomPrecomp a.toRepRes M ≫
      (Rep.ihom (Rep.ofMulAction k G' (G' ⧸ c'.range))).map ψ :=
    congrArg₂ (· ≫ ·) (graphCoefficientSequenceRes_τ₃ ..) (graphCoefficientSequenceMap_τ₃ ..)
  have hδ := _root_.groupCohomology.δ_naturality ((Rep.shortExact_res f).2
    (graphCoefficientSequence_shortExact k
      (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M))
    (graphCoefficientSequence_shortExact k
      (graphChainSequence_amalgamEndpoint_shortExact hjc' k h') M') Φ n (n + 1) rfl
  rw [hτ₁, hτ₃] at hδ
  exact (M'.amalgamδ_map_amalgamEvalBase n hφ' h' _).trans congr(($hδ).hom w).symm

/-- **The connecting map `Rep.amalgamδ` is functorial.** Let `f : G' →* G`, `fK b : K' b →* K b` and
`fH : H' →* H` form a morphism of amalgams, let `ψ : Res_f M ⟶ M'` be a coefficient map and let `ψH`
be the same linear map, seen as a coefficient map for `fH`. Then the connecting maps commute with
the maps of the pairs `(fH, ψH)` and `(f, ψ)`. -/
theorem _root_.Rep.amalgamδ_map (hjf : ∀ b, (j b).comp (fK b) = f.comp (j' b))
    (hcf : c.comp fH = f.comp c') (ψ : res f M ⟶ M')
    (ψH : res fH (res (φ false) (res (j false) M)) ⟶ res (φ' false) (res (j' false) M'))
    (hψH : ψH.hom.toLinearMap = ψ.hom.toLinearMap)
    (z : groupCohomology (res (φ false) (res (j false) M)) n) :
    map f ψ (n + 1) (M.amalgamδ n hφ h z) = M'.amalgamδ n hφ' h' (map fH ψH n z) := by
  obtain ⟨w, rfl⟩ := M.map_amalgamEvalBase_surjective (hjc := hjc) n
    (PushoutI.base_injective_of_injective_lift hφ h.injective) z
  let a : (G' ⧸ c'.range) →ₑ[f] G ⧸ c.range :=
    c.range.quotientMapₑ f (MonoidHom.range_le_comap_range_of_comp_eq hcf.symm)
  have ha (g : G') : a (g : G' ⧸ c'.range) = (f g : G ⧸ c.range) := Subgroup.quotientMapₑ_mk f _ g
  have hev := map_comp_map_amalgamEvalBase M n hjc hjc' a hcf (by simpa using ha 1) ψ ψH hψH
  have hS := graphCoefficientSequence_shortExact k
    (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M
  -- Pullback along `(f, ψ)` is restriction along `f` followed by the coefficient map `ψ`.
  have hf {A : Rep.{u} k G} {B : Rep.{u} k G'} (χ : res f A ⟶ B) (i : ℕ) :
      map f χ i = map f (𝟙 (res f A)) i ≫ map (MonoidHom.id G') χ i := by
    rw [← map_comp]
    exact map_congr rfl rfl i
  have hδ := δ_naturality f hS ((Rep.shortExact_res f).2 hS) (𝟙 _) n (n + 1) rfl
  rw [M.amalgamδ_map_amalgamEvalBase, hf ψ]
  refine (congrArg (map (MonoidHom.id G') ψ (n + 1)) congr(($hδ).hom w)).trans ?_
  refine (Rep.amalgamδ_map_amalgamEvalBase_ihomPrecomp n h hφ' h' hjf ha ψ _).symm.trans ?_
  refine congrArg (M'.amalgamδ n hφ' h') (Eq.trans ?_ congr(($hev).hom w))
  exact congrArg (map ((j' false).comp (φ' false)) (M'.amalgamEvalBase hjc') n)
    congr(($(hf (f.ihomPrecomp a.toRepRes M ≫
      (Rep.ihom (Rep.ofMulAction k G' (G' ⧸ c'.range))).map ψ) n)).hom w).symm

end Functoriality

/-- The connecting map `Rep.amalgamδ` is natural in the representation. -/
theorem _root_.Rep.amalgamδ_naturality {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : groupCohomology (res (φ false) (res (j false) M)) n) :
    map (MonoidHom.id G) f (n + 1) (M.amalgamδ n hφ h z) =
      M'.amalgamδ n hφ h
        (map (MonoidHom.id H) ((resFunctor (φ false)).map ((resFunctor (j false)).map f)) n z) :=
  Rep.amalgamδ_map (M := M) (M' := M') n hφ h hφ h (f := MonoidHom.id G)
    (fK := fun b ↦ MonoidHom.id (K b)) (fH := MonoidHom.id H) (fun _ ↦ rfl) rfl f
    ((resFunctor (φ false)).map ((resFunctor (j false)).map f)) rfl z

/-- **The Lyndon sequence is exact at the factors.** A pair of classes on the two factors comes from
`Hⁿ(G, M)` exactly when its two restrictions to `H` agree. -/
theorem _root_.Rep.exact_amalgamRes_amalgamDiff :
    Function.Exact (M.amalgamRes n j)
      (M.amalgamDiff n ((hjc false).trans (hjc true).symm)) :=
  Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl k _)
    (e₂ := vertexEquiv M n (PushoutI.injective_of_injective_lift hφ h.injective))
    (e₃ := edgeEquiv M n hjc (PushoutI.base_injective_of_injective_lift hφ h.injective))
    (LinearMap.ext fun z ↦ (vertexMap_resStabilizers M n z).symm)
    (LinearMap.ext fun z ↦ (edgeMap_baseDiff M n hjc z).symm)
    (M.exact_resStabilizers_stabilizerDiff n
      (amalgamEndpoint_edgeRep hjc true) (amalgamEndpoint_edgeRep hjc false)
      (graphChainSequence_amalgamEndpoint_shortExact hjc k h)
      vertexRep_bijective edgeRep_bijective.surjective)

/-- **Descent of an agreeing pair of classes.** Classes `x` and `y` on the two factors of an amalgam
`G = K false ∗_H K true` are the restrictions of one class in `Hⁿ(G, M)` exactly when their
restrictions to `H` agree. -/
theorem _root_.Rep.exists_map_amalgam_eq_iff
    (x : groupCohomology (res (j false) M) n) (y : groupCohomology (res (j true) M) n) :
    (∃ z : groupCohomology M n, map (j false) (𝟙 _) n z = x ∧ map (j true) (𝟙 _) n z = y) ↔
      map (φ false) (𝟙 _) n x = map (φ true) (Rep.isIntertwiningMap_res_res M
        ((hjc false).trans (hjc true).symm)).toRes n y := by
  rw [← sub_eq_zero, ← M.amalgamDiff_apply n ((hjc false).trans (hjc true).symm) (x, y),
    M.exact_amalgamRes_amalgamDiff n hφ h (x, y)]
  exact exists_congr fun z ↦ by rw [M.amalgamRes_apply, Prod.mk_inj]

/-- **The Lyndon sequence is exact at `Hⁿ(H, M)`.** -/
theorem _root_.Rep.exact_amalgamDiff_amalgamδ :
    Function.Exact (M.amalgamDiff n ((hjc false).trans (hjc true).symm))
      (M.amalgamδ n hφ h) :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := vertexEquiv M n (PushoutI.injective_of_injective_lift hφ h.injective))
    (e₂ := edgeEquiv M n hjc (PushoutI.base_injective_of_injective_lift hφ h.injective))
    (e₃ := LinearEquiv.refl k _)
    (LinearMap.ext fun z ↦ (edgeMap_baseDiff M n hjc z).symm)
    (LinearMap.ext fun z ↦ congrArg (M.treeδ n _ _) (LinearEquiv.symm_apply_apply _ z))
    (M.exact_stabilizerDiff_treeδ n (σ := fun _ ↦ ⟨true⟩) (τ := fun _ ↦ ⟨false⟩)
      (amalgamEndpoint_edgeRep hjc true) (amalgamEndpoint_edgeRep hjc false)
      (graphChainSequence_amalgamEndpoint_shortExact hjc k h)
      vertexRep_bijective edgeRep_bijective)

/-- **The Lyndon sequence is exact at `Hⁿ⁺¹(G, M)`.** -/
theorem _root_.Rep.exact_amalgamδ_amalgamRes :
    Function.Exact (M.amalgamδ n hφ h) (M.amalgamRes (n + 1) j) :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := edgeEquiv M n hjc (PushoutI.base_injective_of_injective_lift hφ h.injective))
    (e₂ := LinearEquiv.refl k _)
    (e₃ := vertexEquiv M (n + 1) (PushoutI.injective_of_injective_lift hφ h.injective))
    (LinearMap.ext fun z ↦ congrArg (M.treeδ n _ _) (LinearEquiv.symm_apply_apply _ z))
    (LinearMap.ext fun z ↦ (vertexMap_resStabilizers M (n + 1) z).symm)
    (M.exact_treeδ_resStabilizers n
      (graphChainSequence_amalgamEndpoint_shortExact hjc k h)
      edgeRep_bijective vertexRep_bijective.surjective)

end Sequence

end TauCeti.groupCohomology
