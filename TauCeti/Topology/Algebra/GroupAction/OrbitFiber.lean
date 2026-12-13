/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit spaces of fibres over an embedded orbit

Let a topological group `G` act continuously on a space `X`, let `H` be a subgroup of `G` and let
`ι : G ⧸ H → Y` be a topological embedding of the coset space. Let `f : X → Y` be a continuous map
which is equivariant along `ι`: if `f y = ι q` then `f (g • y) = ι (g • q)`. Typical examples
are an equivariant map `f` into a `G`-space `Y` and the orbit map `ι [g] = g • c` of a point `c`
with stabilizer `H`, or a moment map and the orbit map of a coadjoint orbit. Write

* `S = f⁻¹(ι [1])` for the fibre over the base point, an `H`-invariant subset of `X`, and
* `T = f⁻¹(range ι)` for the preimage of the whole orbit, a `G`-invariant subset of `X`.

Every `G`-orbit in `T` meets `S`, and two points of `S` in the same `G`-orbit lie in the same
`H`-orbit. So, as sets, the orbit space `S / H` is `T / G`. This file shows that this is a
homeomorphism for the subspace and quotient topologies
(`SubMulAction.fiberOrbitRelQuotientHomeomorph`), and that the map `S / H → X / G` is a
topological embedding (`SubMulAction.isEmbedding_orbitRelQuotientMap_of_isEmbedding`).

The embedding hypothesis on `ι` is what makes the topologies agree. A point `y` of `T` near a point
`s ∈ S` has `f y` near `f s = ι [1]` in the orbit, hence, `ι` being an embedding, `f y = ι [k]` for
some `k` near `1`, and `k⁻¹ • y` is a point of `S` near `s`. So the points of `S` near `s` are
reached from the points of `T` near `s` by small elements of `G`, which is the local condition of
`SubMulAction.isEmbedding_orbitRelQuotientMap`. For a coadjoint orbit that is not locally closed,
the orbit map `G ⧸ H → Y` is a continuous injection but not an embedding, and the argument does not
apply.

## Main results

* `SubMulAction.isEmbedding_orbitRelQuotientMap_of_isEmbedding`: the map `S / H → X / G` is a
  topological embedding.
* `SubMulAction.fiberOrbitRelQuotientHomeomorph`: the homeomorphism `S / H ≃ₜ T / G`, sending the
  `H`-orbit of `s` to its `G`-orbit, with inverse sending the `G`-orbit of `t`, where
  `f t = ι [g]`, to the `H`-orbit of `g⁻¹ • t`.
-/

public section

noncomputable section

open Filter MulAction Set Topology

namespace SubMulAction

variable {G X Y : Type*} [Group G] [MulAction G X] {H : Subgroup G} {S : SubMulAction H X}
  {T : SubMulAction G X} {f : X → Y} {ι : G ⧸ H → Y}

/-- A point of `X` whose image under `f` is `ι [g]` is carried into the fibre over the base point
by `g⁻¹`. -/
theorem inv_smul_mem_of_apply_eq
    (hfι : ∀ (g : G) (y : X) (q : G ⧸ H), f y = ι q → f (g • y) = ι (g • q))
    (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H)) {y : X} {g : G} (hy : f y = ι g) :
    g⁻¹ • y ∈ S := by
  rw [hS, hfι g⁻¹ y g hy, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]

/-- Only `H` carries points of the fibre over the base point into that fibre. -/
private theorem mem_of_smul_mem_of_mem (hι : Function.Injective ι)
    (hfι : ∀ (g : G) (y : X) (q : G ⧸ H), f y = ι q → f (g • y) = ι (g • q))
    (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H)) {g : G} {y : X} (hy : y ∈ S)
    (hgy : g • y ∈ S) : g ∈ H := by
  have h := hfι g y _ ((hS y).1 hy)
  rw [(hS _).1 hgy, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h
  simpa using QuotientGroup.eq.1 (hι h)

/-- The inclusion of the fibre `S` into the `G`-invariant set `T` containing it, equivariant along
the inclusion `H → G`. -/
private def inclusionOfLE (hST : ∀ y, y ∈ S → y ∈ T) : S →ₑ[H.subtype] T where
  toFun s := ⟨s, hST s s.property⟩
  map_smul' _ _ := rfl

/-- The orbit map `T / G → X / G` composed with the map `S / H → T / G` induced by the inclusion
is the orbit map `S / H → X / G`. -/
private theorem orbitRelQuotientMap_subtype_comp_orbitRelQuotientMap_inclusionOfLE
    (hST : ∀ y, y ∈ S → y ∈ T) :
    T.subtype.orbitRelQuotientMap ∘ (inclusionOfLE hST).orbitRelQuotientMap =
      S.orbitRelQuotientMap := by
  ext q
  induction q using Quotient.inductionOn with
  | h s =>
    simp only [Function.comp_apply, MulActionHom.orbitRelQuotientMap_mk, orbitRelQuotientMap_mk]
    rfl

private theorem mem_of_mem (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H))
    (hT : ∀ y, y ∈ T ↔ f y ∈ range ι) (y : X) (hy : y ∈ S) : y ∈ T :=
  (hT y).2 ⟨_, ((hS y).1 hy).symm⟩

/-- Every `G`-orbit in `T` meets the fibre `S`: a point `t` with `f t = ι [g]` has the translate
`g⁻¹ • t` in `S`. -/
private theorem surjective_orbitRelQuotientMap_inclusionOfLE
    (hfι : ∀ (g : G) (y : X) (q : G ⧸ H), f y = ι q → f (g • y) = ι (g • q))
    (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H)) (hT : ∀ y, y ∈ T ↔ f y ∈ range ι) :
    Function.Surjective (inclusionOfLE (mem_of_mem hS hT)).orbitRelQuotientMap := by
  intro q
  induction q using Quotient.inductionOn with | h t =>
  obtain ⟨q, hq⟩ := (hT t).1 t.property
  induction q using QuotientGroup.induction_on with | H g =>
  refine ⟨Quotient.mk _ ⟨g⁻¹ • (t : X), inv_smul_mem_of_apply_eq hfι hS hq.symm⟩, ?_⟩
  rw [MulActionHom.orbitRelQuotientMap_mk]
  exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g⁻¹, rfl⟩))

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]
  [TopologicalSpace Y]

/-- **The fibre over an embedded orbit has an embedded orbit space.** Let `ι : G ⧸ H → Y` be a
topological embedding and `f : X → Y` a continuous map, equivariant along `ι`, whose fibre over
the base point `ι [1]` is `S`. Then the map `S / H → X / G` sending the `H`-orbit of a point of
`S` to its `G`-orbit is a topological embedding. -/
theorem isEmbedding_orbitRelQuotientMap_of_isEmbedding (hf : Continuous f) (hι : IsEmbedding ι)
    (hfι : ∀ (g : G) (y : X) (q : G ⧸ H), f y = ι q → f (g • y) = ι (g • q))
    (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H)) :
    IsEmbedding S.orbitRelQuotientMap := by
  refine S.isEmbedding_orbitRelQuotientMap
    (fun g y hy hgy ↦ mem_of_smul_mem_of_mem hι.injective hfι hS hy hgy) fun s hs O hO ↦ ?_
  -- Small `k` and `y` near `s` give `k⁻¹ • y ∈ O`.
  have hcont : Tendsto (fun p : G × X ↦ p.1⁻¹ • p.2) (𝓝 (1, s)) (𝓝 s) :=
    (by fun_prop : Continuous fun p : G × X ↦ p.1⁻¹ • p.2).tendsto' (1, s) s (by simp)
  obtain ⟨W, hW, U, hU, hWU⟩ := mem_nhds_prod_iff.1 (hcont hO)
  -- The images in the orbit of the small elements form a neighbourhood of `ι [1]` in the orbit.
  have hWι : ι '' (((↑) : G → G ⧸ H) '' W) ∈ 𝓝[range ι] ι ((1 : G) : G ⧸ H) :=
    hι.isInducing.image_mem_nhdsWithin (QuotientGroup.isOpenMap_coe.image_mem_nhds hW)
  obtain ⟨V, hV, hVι⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hWι
  have hfs : f s = ι ((1 : G) : G ⧸ H) := (hS s).1 hs
  filter_upwards [hU, hf.continuousAt.preimage_mem_nhds (hfs ▸ hV)] with y hyU hyV
  rintro ⟨g, hg⟩
  -- `f y = ι [g⁻¹]` lies in the orbit near `ι [1]`, so it is `ι [k]` for a small `k`.
  have hy : f y = ι ((g⁻¹ : G) : G ⧸ H) := by
    have h := hfι g⁻¹ _ _ ((hS _).1 hg)
    rwa [inv_smul_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, hk'⟩ := hVι ⟨hyV, ((g⁻¹ : G) : G ⧸ H), hy.symm⟩
  exact ⟨k⁻¹, inv_smul_mem_of_apply_eq hfι hS hk'.symm, hWU (mk_mem_prod hk hyU)⟩

variable (hf : Continuous f) (hι : IsEmbedding ι)
  (hfι : ∀ (g : G) (y : X) (q : G ⧸ H), f y = ι q → f (g • y) = ι (g • q))
  (hS : ∀ y, y ∈ S ↔ f y = ι ((1 : G) : G ⧸ H)) (hT : ∀ y, y ∈ T ↔ f y ∈ range ι)

include hf hι hfι hS hT in
/-- The map `S / H → T / G` induced by the inclusion is a topological embedding: composed with
the embedding `T / G → X / G` it is the embedding `S / H → X / G`. -/
private theorem isEmbedding_orbitRelQuotientMap_inclusionOfLE :
    IsEmbedding (inclusionOfLE (mem_of_mem hS hT)).orbitRelQuotientMap := by
  rw [← (T.subtype.isEmbedding_orbitRelQuotientMap IsEmbedding.subtypeVal
    Function.surjective_id).of_comp_iff,
    orbitRelQuotientMap_subtype_comp_orbitRelQuotientMap_inclusionOfLE]
  exact isEmbedding_orbitRelQuotientMap_of_isEmbedding hf hι hfι hS

/-- **The orbit space of the fibre over an embedded orbit.** Let `ι : G ⧸ H → Y` be a topological
embedding and `f : X → Y` a continuous map, equivariant along `ι`, with fibre `S` over the base
point `ι [1]` and preimage `T` of the orbit `range ι`. Then the map sending the `H`-orbit of a
point of `S` to its `G`-orbit in `T` is a homeomorphism `S / H ≃ₜ T / G`. -/
def fiberOrbitRelQuotientHomeomorph :
    orbitRel.Quotient H S ≃ₜ orbitRel.Quotient G T :=
  (Equiv.ofBijective _ ⟨(isEmbedding_orbitRelQuotientMap_inclusionOfLE hf hι hfι hS hT).injective,
    surjective_orbitRelQuotientMap_inclusionOfLE hfι hS hT⟩).toHomeomorphOfIsInducing
    (isEmbedding_orbitRelQuotientMap_inclusionOfLE hf hι hfι hS hT).isInducing

/-- The homeomorphism `S / H ≃ₜ T / G` sends the `H`-orbit of `s` to the `G`-orbit of `s`. -/
@[simp]
theorem fiberOrbitRelQuotientHomeomorph_mk (s : S) :
    fiberOrbitRelQuotientHomeomorph hf hι hfι hS hT (Quotient.mk _ s) =
      Quotient.mk _ ⟨(s : X), (hT s).2 ⟨_, ((hS s).1 s.property).symm⟩⟩ :=
  MulActionHom.orbitRelQuotientMap_mk _ s

/-- The inverse of the homeomorphism `S / H ≃ₜ T / G` sends the `G`-orbit of a point `t` of `T`
with `f t = ι [g]` to the `H`-orbit of the point `g⁻¹ • t` of `S`. -/
theorem fiberOrbitRelQuotientHomeomorph_symm_mk (t : T) {g : G} (hg : f t = ι g) :
    (fiberOrbitRelQuotientHomeomorph hf hι hfι hS hT).symm (Quotient.mk _ t) =
      Quotient.mk _ ⟨g⁻¹ • (t : X), inv_smul_mem_of_apply_eq hfι hS hg⟩ := by
  rw [Homeomorph.symm_apply_eq, fiberOrbitRelQuotientHomeomorph_mk]
  exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g, Subtype.ext (smul_inv_smul g _)⟩))

end SubMulAction
