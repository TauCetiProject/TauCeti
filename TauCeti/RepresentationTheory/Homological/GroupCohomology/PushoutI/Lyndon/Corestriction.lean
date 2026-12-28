/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PushoutI.Lyndon
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction.Naturality
import TauCeti.GroupTheory.PushoutI.Basic
import TauCeti.GroupTheory.PushoutI.Map

/-!
# Corestriction and the Lyndon sequence of an amalgam

Let `G = K false ∗_H K true` be an amalgam, presented by injective homomorphisms `φ b : H →* K b`
and homomorphisms `j b : K b →* G` with composite `c : H →* G`, and let `S ≤ G` be a subgroup of
finite index with preimages `SK b ≤ K b` and `SH ≤ H`. If `H` meets every coset of `S` in `G`, then
`S` is the amalgam `SK false ∗_SH SK true`
(`Monoid.PushoutI.lift_bijective_of_surjective_quotient`), and both groups have a Lyndon sequence.
This file proves that corestriction from `S`, `SK b` and `SH` is a morphism from the Lyndon sequence
of `S` to that of `G`.

More generally, let `f : S →* G'`, `fK b : SK b →* K' b` and `fH : SH →* H'` be a morphism from the
amalgam `S` to another amalgam `G' = K' false ∗_H' K' true`, with a coefficient map `ψ` from a
representation `M'` of `G'`. Pullback along these homomorphisms followed by corestriction is an
operator `Hⁿ(G', M') → Hⁿ(G, M)`, and there are operators of the same form on the factors and on the
amalgamated subgroups. These operators commute with the three maps of the Lyndon sequences. Maps
attached to a double coset have this form; they are treated in
`TauCeti.RepresentationTheory.Homological.GroupCohomology.PushoutI.Lyndon.DoubleCoset`.

## Main results

* `Rep.amalgamRes_corestriction_map`, `Rep.amalgamDiff_corestriction_map`,
  `Rep.amalgamδ_corestriction_map`: pullback followed by corestriction commutes with the
  restrictions to the factors, with the difference of the restrictions to the amalgamated subgroups,
  and with the connecting maps. Corestriction itself is the case where `f`, `fK b` and `fH` are the
  identity.

## Implementation notes

The coefficient maps on the subgroups are hypotheses on the values of their linear maps. The
representation `M` of `G` can be restricted to `SH` through `S` or through `H`; both act on the
module `M` by the same formula, but the homomorphisms are only propositionally equal. Hypotheses on
the values make the results apply to any presentation of the coefficients.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), proof of Lemma 9.6.
-/

public section

noncomputable section

open CategoryTheory Monoid _root_.Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G H : Type u} {K : Bool → Type u} [CommRing k] [Group G] [Group H] [∀ b, Group (K b)]
  {φ : ∀ b, H →* K b} {j : ∀ b, K b →* G} {c : H →* G} {hjc : ∀ b, (j b).comp (φ b) = c}
  {S : Subgroup G} {SK : ∀ b, Subgroup (K b)} {SH : Subgroup H}
  {φS : ∀ b, SH →* SK b} {jS : ∀ b, SK b →* S} {cS : SH →* S}
  {hjcS : ∀ b, (jS b).comp (φS b) = cS}

/-- If `SH` contains the preimage of `S` in `H`, then its image in `S` is the intersection of `S` with
the image of `H`. -/
private theorem range_eq_comap_range (hcS : S.subtype.comp cS = c.comp SH.subtype)
    (hSH : S.comap c ≤ SH) : cS.range = c.range.comap S.subtype := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (DFunLike.congr_fun hcS y).symm⟩
  · rintro ⟨y, hy⟩
    have hy' : c y ∈ S := hy ▸ x.property
    exact ⟨⟨y, hSH hy'⟩, S.subtype_injective ((DFunLike.congr_fun hcS ⟨y, hSH hy'⟩).trans hy)⟩

/-- If `H` meets every coset of `S`, then `S` meets every coset of `H`. -/
private theorem surjective_subtype_quotient_range
    (hsurj : Function.Surjective fun x : H ↦ (c x : G ⧸ S)) :
    Function.Surjective fun g : S ↦ (S.subtype g : G ⧸ c.range) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx⟩ := hsurj ((g⁻¹ : G) : G ⧸ S)
  exact ⟨⟨g * c x, by simpa using inv_mem (QuotientGroup.eq.1 hx)⟩, QuotientGroup.eq.2 (by simp)⟩

/-- Pullback of cochains along a bijection of the edges that is equivariant for `S ≤ G` induces a
bijection on the cohomology of `S`. -/
private theorem map_ihomPrecomp_bijective (M : Rep.{u} k G) (n : ℕ)
    {a : (S ⧸ cS.range) →ₑ[S.subtype] G ⧸ c.range} (ha : Function.Bijective a) :
    Function.Bijective (map
      (A := res S.subtype ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M))
      (B := (Rep.ihom (Rep.ofMulAction k S (S ⧸ cS.range))).obj (res S.subtype M))
      (MonoidHom.id S) (S.subtype.ihomPrecomp a.toRepRes M) n) := by
  have hL : (a.toRepRes (k := k)).hom.toLinearMap =
      (MonoidAlgebra.mapDomainLinearEquiv k k (Equiv.ofBijective a ha)).toLinearMap := by
    refine (MonoidAlgebra.basis _ k).ext fun x ↦ ?_
    rw [MonoidAlgebra.basis_apply]
    exact (a.toRepRes_hom_single x 1).trans
      (MonoidAlgebra.mapDomainLinearEquiv_single (R := k) (Equiv.ofBijective a ha) 1 x).symm
  have ha' : Function.Bijective (a.toRepRes (k := k)).hom := by
    have h := (MonoidAlgebra.mapDomainLinearEquiv k k (Equiv.ofBijective a ha)).bijective
    rw [← LinearEquiv.coe_toLinearMap, ← hL] at h
    exact h
  exact map_bijective (f := MonoidHom.id S) Function.bijective_id
    (S.subtype.ihomPrecomp_bijective ha' M) n

/-- The connecting map of the amalgam `S`, on the evaluation at the base edge of a class of `S` with
coefficients in the cochains on the edges of the graph of `G`, is the connecting map of the
coefficient sequence of that graph, restricted to `S`. -/
private theorem amalgamδ_map_ihomPrecomp (M : Rep.{u} k G) (n : ℕ)
    (h : Function.Bijective (PushoutI.lift j c hjc))
    (hφS' : ∀ b, Function.Injective (φS b))
    (hS : Function.Bijective (PushoutI.lift jS cS hjcS))
    (hjS : ∀ b x, (jS b x : G) = j b x)
    {a : (S ⧸ cS.range) →ₑ[S.subtype] G ⧸ c.range}
    (ha : ∀ g : S, a (g : S ⧸ cS.range) = ((g : G) : G ⧸ c.range))
    (w : groupCohomology (res S.subtype ((Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M)) n) :
    (res S.subtype M).amalgamδ n hφS' hS (map ((jS false).comp (φS false))
      ((res S.subtype M).amalgamEvalBase hjcS) n
        (map (MonoidHom.id S) (S.subtype.ihomPrecomp a.toRepRes M) n w)) =
      δ ((Rep.shortExact_res S.subtype).2 (graphCoefficientSequence_shortExact k
        (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M)) n (n + 1) rfl w := by
  have hjf (b : Bool) : (j b).comp (SK b).subtype = S.subtype.comp (jS b) :=
    MonoidHom.ext fun x ↦ (hjS b x).symm
  have hab := amalgamEndpoint_apply_edge hjc hjcS hjf ha
  let Φ := graphCoefficientSequenceRes S.subtype a (amalgamVertexMap S.subtype hjf) (hab true)
    (hab false) M
  have hΦ := _root_.groupCohomology.δ_naturality ((Rep.shortExact_res S.subtype).2
    (graphCoefficientSequence_shortExact k
      (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M))
    (graphCoefficientSequence_shortExact k
      (graphChainSequence_amalgamEndpoint_shortExact hjcS k hS) (res S.subtype M)) Φ n (n + 1) rfl
  rw [graphCoefficientSequenceRes_τ₁, graphCoefficientSequenceRes_τ₃] at hΦ
  refine ((res S.subtype M).amalgamδ_map_amalgamEvalBase n hφS' hS _).trans ?_
  refine (congr(($hΦ).hom w)).symm.trans ?_
  exact congr(($(_root_.groupCohomology.map_id ..)).hom _)

variable [S.FiniteIndex] [SH.FiniteIndex] (M : Rep.{u} k G) (n : ℕ)

/-- **Corestriction commutes with the connecting maps of the Lyndon sequences.** Let `S` be a
finite-index subgroup of an amalgam `G = K false ∗_H K true`, let `S = SK false ∗_SH SK true` be the
amalgam of subgroups `SK b ≤ K b` along `SH ≤ H` through restrictions `jS b` of `j b`, and suppose
that `SH` contains the preimage of `S` in `H` and that `H` meets every coset of `S` in `G`. Then
`cor_S ∘ δ_S = δ_G ∘ cor_{SH} : Hⁿ(SH, M) → Hⁿ⁺¹(G, M)`, where `ι` identifies the restrictions of
`M` to `SH` through `S` and through `H`. -/
private theorem amalgamδ_corestriction (hφ : ∀ b, Function.Injective (φ b))
    (h : Function.Bijective (PushoutI.lift j c hjc))
    (hφS' : ∀ b, Function.Injective (φS b))
    (hS : Function.Bijective (PushoutI.lift jS cS hjcS))
    (hjS : ∀ b x, (jS b x : G) = j b x) (hcS : S.subtype.comp cS = c.comp SH.subtype)
    (hSH : S.comap c ≤ SH) (hsurj : Function.Surjective fun x : H ↦ (c x : G ⧸ S))
    (ι : res (φS false) (res (jS false) (res S.subtype M)) ⟶
      res SH.subtype (res (φ false) (res (j false) M))) (hι : ι.hom.toLinearMap = LinearMap.id)
    (y : groupCohomology (res (φS false) (res (jS false) (res S.subtype M))) n) :
    corestriction S M (n + 1) ((res S.subtype M).amalgamδ n hφS' hS y) =
      M.amalgamδ n hφ h (corestriction SH (res (φ false) (res (j false) M)) n
        (map (MonoidHom.id SH) ι n y)) := by
  -- The bijection from the edges `S ⧸ SH` of the graph of the amalgam `S` to those of `G`.
  have hrange := range_eq_comap_range hcS hSH
  let a := c.range.quotientMapₑ S.subtype hrange.le
  have ha : Function.Bijective a := ⟨Subgroup.quotientMapₑ_injective hrange,
    Subgroup.quotientMapₑ_surjective _ (surjective_subtype_quotient_range hsurj)⟩
  have ha' (g : S) : a (g : S ⧸ cS.range) = ((g : G) : G ⧸ c.range) :=
    Subgroup.quotientMapₑ_mk S.subtype _ g
  obtain ⟨u, rfl⟩ := (res S.subtype M).map_amalgamEvalBase_surjective (hjc := hjcS) n
    (PushoutI.base_injective_of_injective_lift hφS' hS.injective) y
  obtain ⟨w, rfl⟩ := (map_ihomPrecomp_bijective M n ha).surjective u
  let E := (Rep.ihom (Rep.ofMulAction k G (G ⧸ c.range))).obj M
  let ε : res ((jS false).comp (φS false)) (res S.subtype E) ⟶
      res SH.subtype (res (φ false) (res (j false) M)) :=
    (resFunctor ((jS false).comp (φS false))).map (S.subtype.ihomPrecomp a.toRepRes M) ≫
      (res S.subtype M).amalgamEvalBase hjcS ≫ ι
  -- `ε` is a composite of morphisms, one of them restricted, and its linear map is the composite.
  have hε : ε.hom.toLinearMap = (M.amalgamEvalBase hjc).hom.toLinearMap := by
    refine LinearMap.ext fun ℓ ↦ (LinearMap.congr_fun hι _).trans ?_
    exact M.amalgamEvalBase_hom_ihomPrecomp hjc hjcS a (ha' 1) ℓ
  have hw := map_comp_corestriction_of_surjective_quotient (S := S) (S' := SH)
    (f := (j false).comp (φ false)) (f' := (jS false).comp (φS false))
    (fun x ↦ by rw [hjc, hjcS]; exact DFunLike.congr_fun hcS x) (by rwa [hjc]) (by rwa [hjc])
    (M.amalgamEvalBase hjc) ε hε n
  refine (congrArg _ (amalgamδ_map_ihomPrecomp M n h hφS' hS hjS ha' w)).trans ?_
  refine (congr(($(δ_comp_corestriction S (graphCoefficientSequence_shortExact k
    (graphChainSequence_amalgamEndpoint_shortExact hjc k h) M) n (n + 1) rfl)).hom w)).trans ?_
  refine (M.amalgamδ_map_amalgamEvalBase n hφ h _).symm.trans (congrArg _ ?_)
  refine (congr(($hw).hom w)).symm.trans
    (congrArg (corestriction SH (res (φ false) (res (j false) M)) n) ?_)
  have h₁ : map ((jS false).comp (φS false)) ε n =
      map (A := res S.subtype E) (B := (Rep.ihom (Rep.ofMulAction k S (S ⧸ cS.range))).obj
        (res S.subtype M)) (MonoidHom.id S) (S.subtype.ihomPrecomp a.toRepRes M) n ≫
      map ((jS false).comp (φS false)) ((res S.subtype M).amalgamEvalBase hjcS) n ≫
        map (MonoidHom.id SH) ι n := by
    rw [← map_comp, ← map_comp]
    -- Both sides have the composite of the three linear maps in the definition of `ε`.
    exact map_congr rfl rfl n
  exact congr(($h₁).hom w)

/-! ### Pullback followed by corestriction -/

section Pullback

variable {G' H' : Type u} {K' : Bool → Type u} [Group G'] [Group H'] [∀ b, Group (K' b)]
  {φ' : ∀ b, H' →* K' b} {j' : ∀ b, K' b →* G'} {c' : H' →* G'}
  {hjc' : ∀ b, (j' b).comp (φ' b) = c'} {M' : Rep.{u} k G'}
  {f : S →* G'} {fK : ∀ b, SK b →* K' b} {fH : SH →* H'}

/-- **Pullback followed by corestriction commutes with the restrictions to the factors.** Let
`S ≤ G` have finite index and preimages `SK b ≤ K b`, and let every `K b` meet every coset of `S`.
Let `f : S →* G'` and `fK b : SK b →* K' b` be compatible with `j b : K b →* G` and
`j' b : K' b →* G'`, and let the coefficient maps `ψ` and `ψK b` have the same underlying linear
map. Then `Rep.amalgamRes` carries the operator `cor_S ∘ (f, ψ)^*` to the pair of the operators
`cor_{SK b} ∘ (fK b, ψK b)^*`. -/
theorem _root_.Rep.amalgamRes_corestriction_map [∀ b, (SK b).FiniteIndex]
    (hSK : ∀ b x, x ∈ SK b ↔ j b x ∈ S)
    (hsurj : ∀ b, Function.Surjective fun x : K b ↦ (j b x : G ⧸ S))
    (hjf : ∀ b (x : SK b) (y : S), (y : G) = j b x → f y = j' b (fK b x))
    (ψ : res f M' ⟶ res S.subtype M)
    (ψK : ∀ b, res (fK b) (res (j' b) M') ⟶ res (SK b).subtype (res (j b) M))
    (hψK : ∀ b, (ψK b).hom.toLinearMap = ψ.hom.toLinearMap) (z : groupCohomology M' n) :
    M.amalgamRes n j (corestriction S M n (map f ψ n z)) =
      (corestriction (SK false) (res (j false) M) n
          (map (fK false) (ψK false) n (M'.amalgamRes n j' z).1),
        corestriction (SK true) (res (j true) M) n
          (map (fK true) (ψK true) n (M'.amalgamRes n j' z).2)) := by
  -- The coefficient maps of the restrictions are identities, so both composites are `ψ`.
  have hb (b : Bool) := map_comp_corestriction_comp_map (hSK b) (hsurj b) (hjf b)
    (𝟙 (res (j b) M)) (𝟙 (res (j' b) M')) ψ (ψK b) (by rw [hψK]; rfl) n
  rw [Rep.amalgamRes_apply, Rep.amalgamRes_apply]
  exact Prod.ext (congr(($(hb false)).hom z) :) (congr(($(hb true)).hom z) :)

omit [S.FiniteIndex] in
/-- **Pullback followed by corestriction commutes with the difference of the restrictions.** Let
`SK b ≤ K b` be subgroups of finite index with the same preimage `SH ≤ H`, and let `H` meet every
coset of `SK b` in `K b`. Let `fK b : SK b →* K' b` and `fH : SH →* H'` be compatible with
`φ b : H →* K b` and `φ' b : H' →* K' b`, and let the coefficient maps `ψK b` and `ψH` have the same
underlying linear map. Then `Rep.amalgamDiff` carries the operators `cor_{SK b} ∘ (fK b, ψK b)^*` to
the operator `cor_{SH} ∘ (fH, ψH)^*`.

If the `SK b` and `SH` are the preimages of a subgroup `S ≤ G` and `H` meets every coset of `S` in
`G`, then `H` meets every coset of `SK b` in `K b`. -/
theorem _root_.Rep.amalgamDiff_corestriction_map [∀ b, (SK b).FiniteIndex]
    (hj : (j false).comp (φ false) = (j true).comp (φ true))
    (hj' : (j' false).comp (φ' false) = (j' true).comp (φ' true))
    (hSH : ∀ b x, x ∈ SH ↔ φ b x ∈ SK b)
    (hsurj : ∀ b, Function.Surjective fun x : H ↦ (φ b x : K b ⧸ SK b))
    (hφf : ∀ b (x : SH) (y : SK b), (y : K b) = φ b x → fK b y = φ' b (fH x))
    (ψK : ∀ b, res (fK b) (res (j' b) M') ⟶ res (SK b).subtype (res (j b) M))
    (ψH : res fH (res (φ' false) (res (j' false) M')) ⟶
      res SH.subtype (res (φ false) (res (j false) M)))
    (hψK : ∀ b, (ψK b).hom.toLinearMap = ψH.hom.toLinearMap)
    (z : groupCohomology (res (j' false) M') n × groupCohomology (res (j' true) M') n) :
    M.amalgamDiff n hj
        (corestriction (SK false) (res (j false) M) n (map (fK false) (ψK false) n z.1),
          corestriction (SK true) (res (j true) M) n (map (fK true) (ψK true) n z.2)) =
      corestriction SH (res (φ false) (res (j false) M)) n
        (map fH ψH n (M'.amalgamDiff n hj' z)) := by
  -- The coefficient maps of the restrictions have the identity as their linear map, so the
  -- composites with `ψK b` and with `ψH` are definitionally these linear maps.
  have h₀ := map_comp_corestriction_comp_map (hSH false) (hsurj false) (hφf false)
    (𝟙 (res (φ false) (res (j false) M))) (𝟙 (res (φ' false) (res (j' false) M'))) (ψK false) ψH
    (by rw [hψK]; rfl) n
  have h₁ := map_comp_corestriction_comp_map (hSH true) (hsurj true) (hφf true)
    (Rep.isIntertwiningMap_res_res M hj).toRes (Rep.isIntertwiningMap_res_res M' hj').toRes
    (ψK true) ψH (by
      rw [hψK, Representation.IsIntertwiningMap.toRes_hom_toLinearMap,
        Representation.IsIntertwiningMap.toRes_hom_toLinearMap]
      rfl) n
  rw [Rep.amalgamDiff_apply, Rep.amalgamDiff_apply, map_sub, map_sub]
  exact congrArg₂ (· - ·) (congr(($h₀).hom z.1) :) (congr(($h₁).hom z.2) :)

/-- **Pullback followed by corestriction commutes with the connecting maps.** Let `S ≤ G` be a
subgroup of finite index of an amalgam `G = K false ∗_H K true`, with preimages `SK b ≤ K b` and
`SH ≤ H`, such that `H` meets every coset of `S`. Let `f : S →* G'`, `fK b : SK b →* K' b` and
`fH : SH →* H'` be compatible with the homomorphisms of `G` and of a second amalgam
`G' = K' false ∗_H' K' true`, and let the coefficient maps `ψ` and `ψH` have the same underlying
linear map. Then the connecting maps of the two amalgams carry the operator `cor_{SH} ∘ (fH, ψH)^*`
to the operator `cor_S ∘ (f, ψ)^*`. -/
theorem _root_.Rep.amalgamδ_corestriction_map (hφ : ∀ b, Function.Injective (φ b))
    (h : Function.Bijective (PushoutI.lift j c hjc)) (hφ' : ∀ b, Function.Injective (φ' b))
    (h' : Function.Bijective (PushoutI.lift j' c' hjc'))
    (hSK : ∀ b x, x ∈ SK b ↔ j b x ∈ S) (hSH : ∀ x, x ∈ SH ↔ c x ∈ S)
    (hsurj : Function.Surjective fun x : H ↦ (c x : G ⧸ S))
    (hjf : ∀ b (x : SK b) (y : S), (y : G) = j b x → f y = j' b (fK b x))
    (hcf : ∀ (x : SH) (y : S), (y : G) = c x → f y = c' (fH x))
    (ψ : res f M' ⟶ res S.subtype M)
    (ψH : res fH (res (φ' false) (res (j' false) M')) ⟶
      res SH.subtype (res (φ false) (res (j false) M)))
    (hψH : ψH.hom.toLinearMap = ψ.hom.toLinearMap)
    (z : groupCohomology (res (φ' false) (res (j' false) M')) n) :
    corestriction S M (n + 1) (map f ψ (n + 1) (M'.amalgamδ n hφ' h' z)) =
      M.amalgamδ n hφ h (corestriction SH (res (φ false) (res (j false) M)) n
        (map fH ψH n z)) := by
  let jS (b : Bool) : SK b →* S :=
    ((j b).comp (SK b).subtype).codRestrict S fun x ↦ (hSK b x).1 x.property
  let φS (b : Bool) : SH →* SK b :=
    ((φ b).comp SH.subtype).codRestrict (SK b) fun x ↦ (hSK b _).2 <| by
      simpa [← hjc b] using (hSH x).1 x.property
  let cS : SH →* S := (c.comp SH.subtype).codRestrict S fun x ↦ (hSH x).1 x.property
  have hjcS (b : Bool) : (jS b).comp (φS b) = cS :=
    MonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (hjc b) (x : H))
  have hcS : S.subtype.comp cS = c.comp SH.subtype := MonoidHom.ext fun _ ↦ rfl
  have hS : Function.Bijective (PushoutI.lift jS cS hjcS) :=
    PushoutI.lift_bijective_of_surjective_quotient h hφ hjcS S.subtype_injective
      (fK := fun b ↦ (SK b).subtype) (fun b ↦ (SK b).subtype_injective) (fH := SH.subtype)
      SH.subtype_injective (fun _ ↦ MonoidHom.ext fun _ ↦ rfl) (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)
      hcS.symm (fun b x hx ↦ by simpa [hSK] using hx) (fun x hx ↦ by simpa [hSH] using hx)
      (by rwa [S.range_subtype])
  have hφS (b : Bool) : Function.Injective (φS b) := fun x y hxy ↦
    Subtype.ext (hφ b (congrArg Subtype.val hxy))
  -- The coefficients of `SH` read through `S` and through `H`.
  have hι : ((j false).comp (φ false)).comp SH.subtype =
      (S.subtype.comp (jS false)).comp (φS false) := MonoidHom.ext fun _ ↦ rfl
  let ι : res (φS false) (res (jS false) (res S.subtype M)) ⟶
      res SH.subtype (res (φ false) (res (j false) M)) :=
    (Rep.isIntertwiningMap_res_res M hι).toRes
  let ι' : res SH.subtype (res (φ false) (res (j false) M)) ⟶
      res (φS false) (res (jS false) (res S.subtype M)) :=
    (Rep.isIntertwiningMap_res_res M hι.symm).toRes
  have hι' : ι'.hom.toLinearMap = LinearMap.id :=
    Representation.IsIntertwiningMap.toRes_hom_toLinearMap _
  have hδ := Rep.amalgamδ_map n hφ' h' hφS hS (f := f) (fK := fK) (fH := fH)
    (fun b ↦ MonoidHom.ext fun x ↦ (hjf b x (jS b x) rfl).symm)
    (MonoidHom.ext fun x ↦ (hcf x (cS x) rfl).symm) ψ (ψH ≫ ι')
    (LinearMap.ext fun x ↦ (LinearMap.congr_fun hι' (ψH.hom x)).trans (LinearMap.congr_fun hψH x)) z
  have hι₀ : ι.hom.toLinearMap = LinearMap.id :=
    Representation.IsIntertwiningMap.toRes_hom_toLinearMap _
  -- The linear maps of `ψH ≫ ι'` and `(ψH ≫ ι') ≫ ι` are the composites with those of `ι'` and `ι`,
  -- which are the identity.
  have hc : map fH (ψH ≫ ι') n ≫ map (MonoidHom.id SH) ι n = map fH ψH n := by
    rw [← map_comp]
    exact map_congr rfl (LinearMap.ext fun x ↦ (LinearMap.congr_fun hι₀ (ι'.hom (ψH.hom x))).trans
      (LinearMap.congr_fun hι' (ψH.hom x))) n
  refine (congrArg _ hδ).trans ?_
  refine (amalgamδ_corestriction M n hφ h hφS hS (fun _ _ ↦ rfl) hcS (fun x ↦ (hSH x).2) hsurj
    ι hι₀ _).trans ?_
  exact congrArg (fun y ↦ M.amalgamδ n hφ h
    (corestriction SH (res (φ false) (res (j false) M)) n y)) (congr(($hc).hom z) :)

end Pullback

end TauCeti.groupCohomology
