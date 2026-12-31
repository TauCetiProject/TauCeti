/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.FixedSum
public import TauCeti.LinearAlgebra.PiTensorProduct.Decomposition
public import TauCeti.LinearAlgebra.PiTensorProduct.KoszulReindex
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.FactorPerm

/-!
# The representation of a group permuting the factors of a graded tensor power

Let `𝒢` be a `ℤ`-grading of a `k`-module `M`, and let a group `G` act on a finite linear order `ι`.
Then `G` permutes the factors of the tensor power `⨂[k] _ : ι, M` with the Koszul signs, and
preserves the total degree. This file defines the part of total degree `t` as an object of
`Rep k G`. It is the graded version of `TauCeti.factorPermRep`.

A group element `g` maps the part of multidegree `p` into the part of multidegree `i ↦ p (g⁻¹ • i)`.
If `q` is the number of factors, then the part of multidegree `(s, …, s)`, in total degree `q * s`,
is the tensor power of the piece `M_s`, on which `g` acts by permuting the factors and multiplying
by `sign g ^ s`, where `sign g` is the sign of the permutation of `ι` by `g`. If these scalars are
trivial in `k`, the unsigned representation `TauCeti.factorPermRep` on the tensor power of `M_s` is
therefore a direct summand of the part of total degree `q * s`.

## Main definitions

* `TauCeti.koszulFactorPermRep G ι 𝒢 t`: the representation of `G` on the part of total degree `t`
  of the tensor power, with Koszul signs.
* `TauCeti.koszulFactorPermMap`: the morphism induced by a linear map of degree zero.
* `TauCeti.tprodConstOfPiece`: the tensor `⨂ₜ i, x`, for `x` in `M_s`, in total degree `q * s`.
* `TauCeti.koszulFactorPermOfPiece` and `TauCeti.koszulFactorPermToPiece`: the inclusion of the
  tensor power of `M_s` in the part of total degree `q * s`, and its retraction.
* `TauCeti.koszulFactorPermDiagonal`: for a basis `c` of `M_s`, the morphism `c j ↦ ⨂ₜ i, c j`
  from `M_s` with the trivial action to the part of total degree `q * s`.

## Main results

* `TauCeti.coe_koszulFactorPermRep_ρ_of_mem`: the action on a pure tensor of homogeneous factors.
* `TauCeti.koszulFactorPermRep_ρ_mem_multidegreePiece`: a group element permutes the multidegrees.
* `TauCeti.koszulFactorPermOfPiece_comp_koszulFactorPermMap`: the inclusion of the tensor power of
  `M_s` is natural in `M`.
-/

public section

noncomputable section

universe u v w x

open CategoryTheory MulAction Module
open scoped TensorProduct

namespace TauCeti

open TauCeti.PiTensorProduct

section Basic

variable {k : Type u} (G : Type v) (ι : Type w) {M : Type x} [CommRing k] [Group G] [MulAction G ι]
  [Fintype ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ)

/-- The diagonal tensor `⨂ₜ i, x` of an element of degree `s`, in total degree `card ι * s`. -/
def tprodConstOfPiece {s : ℤ} (x : 𝒢.piece s) :
    totalDegreePiece ι (fun _ ↦ 𝒢.piece) (Fintype.card ι * s) :=
  ⟨⨂ₜ[k] _ : ι, (x : M), by
    simpa using tprod_mem_totalDegreePiece_const (ℳ := fun _ : ι ↦ 𝒢.piece) s fun _ ↦ x.property⟩

/-- The underlying tensor of `tprodConstOfPiece`. -/
@[simp]
theorem coe_tprodConstOfPiece {s : ℤ} (x : 𝒢.piece s) :
    (tprodConstOfPiece ι 𝒢 x : ⨂[k] _ : ι, M) = ⨂ₜ[k] _ : ι, (x : M) :=
  (rfl)

variable [LinearOrder ι]

/-- The part of total degree `t` of the tensor power `⨂[k] _ : ι, M` of a graded module, as a
representation of a group `G` acting on `ι`: `g` moves the factor in the slot `i` to the slot
`g • i`, with the Koszul sign. -/
abbrev koszulFactorPermRep (t : ℤ) : Rep.{max u w x} k G :=
  Rep.of <| Representation.subrepresentation
    ((koszulReindexRepresentation 𝒢).comp (toPermHom G ι))
    (totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) fun g z hz ↦ by
      simpa using (isHomogeneous_koszulReindex 𝒢 (toPermHom G ι g)).map_mem hz

/-- A group element acts on the part of total degree `t` by the Koszul-signed reindexing. -/
theorem coe_koszulFactorPermRep_ρ (t : ℤ) (g : G)
    (z : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) :
    ((koszulFactorPermRep G ι 𝒢 t).ρ g z : ⨂[k] _ : ι, M) = koszulReindex 𝒢 (toPerm g) z := by
  rw [Rep.of_ρ, Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
    MonoidHom.comp_apply, koszulReindexRepresentation_apply, toPermHom_apply]

variable {G ι}

/-- The value of the Koszul-signed reindexing along the permutation by `g` on a pure tensor of
homogeneous factors of degrees `p`, with the sign read in `k`. -/
private theorem koszulReindex_toPerm_tprod_of_mem (g : G) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ 𝒢.piece (p i)) :
    koszulReindex 𝒢 (toPerm g) (⨂ₜ[k] i, x i) =
      (((toPerm g : Equiv.Perm ι).reindexKoszulSign p : ℤ) : k) • ⨂ₜ[k] i, x (g⁻¹ • i) := by
  rw [koszulReindex_tprod_of_mem 𝒢 _ hx, Units.smul_def, Int.cast_smul_eq_zsmul]
  simp only [toPerm_symm_apply]

/-- On a pure tensor of homogeneous factors of degrees `p`, a group element `g` moves the factor in
the slot `i` to the slot `g • i`, with the reindexing sign of `p`, read in `k`. -/
theorem coe_koszulFactorPermRep_ρ_of_mem {t : ℤ} (g : G) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ 𝒢.piece (p i)) {z : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t}
    (hz : (z : ⨂[k] _ : ι, M) = ⨂ₜ[k] i, x i) :
    ((koszulFactorPermRep G ι 𝒢 t).ρ g z : ⨂[k] _ : ι, M) =
      (((toPerm g : Equiv.Perm ι).reindexKoszulSign p : ℤ) : k) • ⨂ₜ[k] i, x (g⁻¹ • i) := by
  rw [coe_koszulFactorPermRep_ρ, hz, koszulReindex_toPerm_tprod_of_mem 𝒢 g hx]

variable (ι) in
/-- On the diagonal tensor of an element of degree `s`, a group element acts by the `s`-th power of
the sign of its permutation of the factors. -/
theorem koszulFactorPermRep_ρ_tprodConstOfPiece {s : ℤ} (x : 𝒢.piece s) (g : G) :
    (koszulFactorPermRep G ι 𝒢 _).ρ g (tprodConstOfPiece ι 𝒢 x) =
      (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) •
        tprodConstOfPiece ι 𝒢 x := by
  refine Subtype.ext ?_
  rw [coe_koszulFactorPermRep_ρ_of_mem 𝒢 g (fun _ ↦ x.property) (coe_tprodConstOfPiece ι 𝒢 x),
    Equiv.Perm.reindexKoszulSign_const, Submodule.coe_smul, coe_tprodConstOfPiece]

/-- A group element `g` maps the part of multidegree `p` into the part of multidegree `g • p`, that
is `i ↦ p (g⁻¹ • i)`. -/
theorem koszulFactorPermRep_ρ_mem_multidegreePiece {t : ℤ} (g : G)
    {p : {p : ι → ℤ // ∑ i, p i = t}}
    {v : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t}
    (hv : v ∈ multidegreePiece (fun _ : ι ↦ 𝒢.piece) t p) :
    letI := fixedSumAction G ι t
    (koszulFactorPermRep G ι 𝒢 t).ρ g v ∈ multidegreePiece (fun _ : ι ↦ 𝒢.piece) t (g • p) := by
  let := fixedSumAction G ι t
  rw [mem_multidegreePiece] at hv ⊢
  obtain ⟨y, hy⟩ := hv
  rw [coe_koszulFactorPermRep_ρ, ← hy]
  clear hy
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have hx (i : ι) : (x (g⁻¹ • i) : M) ∈ 𝒢.piece ((g • p).val i) := by
      rw [fixedSumAction_smul_apply]
      exact (x (g⁻¹ • i)).property
    have hmem := tprod_mem_multidegreePiece (fun _ : ι ↦ 𝒢.piece) hx
      (z := ⟨⨂ₜ[k] i, (x (g⁻¹ • i) : M), by
        simpa only [(g • p).property] using tprod_mem_totalDegreePiece hx⟩) rfl
    rw [map_smul, map_smul, PiTensorProduct.map_tprod]
    simp only [Submodule.subtype_apply]
    rw [koszulReindex_toPerm_tprod_of_mem 𝒢 g fun i ↦ (x i).property]
    exact Submodule.smul_mem _ r (Submodule.smul_mem _ _ ((mem_multidegreePiece _).1 hmem))
  | add y z hy hz =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hy hz

end Basic

/-! ### Functoriality -/

section Map

variable {k : Type u} (G : Type v) (ι : Type w) {M N P : Type x} [CommRing k] [Group G]
  [MulAction G ι] [Fintype ι] [LinearOrder ι] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] {𝒢 : InternalGrading k M ℤ}
  {ℋ : InternalGrading k N ℤ} {𝒦 : InternalGrading k P ℤ}

/-- The map of the parts of total degree `t` of the tensor powers induced by a linear map of degree
zero, as a morphism of representations. -/
def koszulFactorPermMap {f : M →ₗ[k] N} (hf : LinearMap.IsHomogeneous f 𝒢.piece ℋ.piece 0)
    (t : ℤ) : koszulFactorPermRep G ι 𝒢 t ⟶ koszulFactorPermRep G ι ℋ t :=
  have h : LinearMap.IsHomogeneous (PiTensorProduct.map fun _ : ι ↦ f)
      (totalDegreePiece ι fun _ ↦ 𝒢.piece) (totalDegreePiece ι fun _ ↦ ℋ.piece) 0 := by
    simpa only [Finset.sum_const_zero] using isHomogeneous_map (a := fun _ : ι ↦ (0 : ℤ)) fun _ ↦ hf
  Rep.ofHom <| (h.restrict t).intertwiningMap_of_isIntertwiningMap _ _ fun g z ↦ Subtype.ext <| by
    rw [h.coe_restrict_apply, coe_koszulFactorPermRep_ρ, coe_koszulFactorPermRep_ρ,
      h.coe_restrict_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      koszulReindex_comp_map 𝒢 ℋ (fun _ ↦ f) fun _ ↦ hf]

/-- The morphism `koszulFactorPermMap` applies the linear map in every factor. -/
@[simp]
theorem coe_koszulFactorPermMap_hom_apply {f : M →ₗ[k] N}
    (hf : LinearMap.IsHomogeneous f 𝒢.piece ℋ.piece 0) {t : ℤ}
    (z : totalDegreePiece ι (fun _ ↦ 𝒢.piece) t) :
    ((koszulFactorPermMap G ι hf t).hom z : ⨂[k] _ : ι, N) =
      PiTensorProduct.map (fun _ : ι ↦ f) (z : ⨂[k] _ : ι, M) :=
  LinearMap.IsHomogeneous.coe_restrict_apply _ t z

/-- The map of tensor powers induced by the identity is the identity. -/
@[simp]
theorem koszulFactorPermMap_id
    (h : LinearMap.IsHomogeneous (LinearMap.id : M →ₗ[k] M) 𝒢.piece 𝒢.piece 0) (t : ℤ) :
    koszulFactorPermMap G ι h t = 𝟙 _ := by
  ext z
  simp only [Representation.IntertwiningMap.coe_toLinearMap]
  rw [coe_koszulFactorPermMap_hom_apply, PiTensorProduct.map_id, LinearMap.id_apply, Rep.id_apply]

/-- The map of tensor powers induced by a composite is the composite. -/
@[reassoc]
theorem koszulFactorPermMap_comp {g : N →ₗ[k] P} {f : M →ₗ[k] N}
    (hg : LinearMap.IsHomogeneous g ℋ.piece 𝒦.piece 0)
    (hf : LinearMap.IsHomogeneous f 𝒢.piece ℋ.piece 0)
    (hgf : LinearMap.IsHomogeneous (g ∘ₗ f) 𝒢.piece 𝒦.piece 0) (t : ℤ) :
    koszulFactorPermMap G ι hgf t =
      koszulFactorPermMap G ι hf t ≫ koszulFactorPermMap G ι hg t := by
  ext z
  simp only [Representation.IntertwiningMap.coe_toLinearMap]
  rw [Rep.comp_apply, coe_koszulFactorPermMap_hom_apply, coe_koszulFactorPermMap_hom_apply,
    coe_koszulFactorPermMap_hom_apply, PiTensorProduct.map_comp, LinearMap.comp_apply]

end Map

/-! ### The tensor power of a homogeneous piece -/

section Piece

variable {k : Type u} {G : Type v} {ι : Type w} {M : Type x} [CommRing k] [Group G] [MulAction G ι]
  [Fintype ι] [LinearOrder ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ) {s : ℤ}
  (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)

include hsign in
/-- If the `s`-th powers of the signs of the permutations of `ι` by `G` are trivial in `k`, then the
Koszul-signed reindexing of a pure tensor of factors of degree `s` has no sign. -/
private theorem koszulReindex_tprod_of_sign (g : G) (x : ι → 𝒢.piece s) :
    koszulReindex 𝒢 (toPerm g) (⨂ₜ[k] i, (x i : M)) = ⨂ₜ[k] i, (x (g⁻¹ • i) : M) := by
  rw [koszulReindex_toPerm_tprod_of_mem 𝒢 g fun i ↦ (x i).property,
    Equiv.Perm.reindexKoszulSign_const, hsign, one_smul]

/-- **The inclusion of the tensor power of a homogeneous piece.** If the `s`-th powers of the signs
of the permutations of `ι` by `G` are trivial in `k`, the inclusion of the degree-`s` piece in `M`
induces a morphism from its tensor power, with the unsigned permutation of the factors, to the part
of total degree `card ι * s` of the tensor power of `M`. -/
def koszulFactorPermOfPiece :
    factorPermRep k G ι (𝒢.piece s) ⟶ koszulFactorPermRep G ι 𝒢 (Fintype.card ι * s) :=
  Rep.ofHom <| ((PiTensorProduct.map fun _ : ι ↦ (𝒢.piece s).subtype).codRestrict
    (totalDegreePiece ι (fun _ ↦ 𝒢.piece) (Fintype.card ι * s)) fun z ↦ by
      -- This is the part of the constant multidegree `(s, …, s)`.
      rw [← coe_totalDegreePieceEquiv_symm_lof (fun _ : ι ↦ 𝒢.piece) (Fintype.card ι * s)
        ⟨fun _ ↦ s, by simp⟩ z]
      exact Subtype.property _).intertwiningMap_of_isIntertwiningMap _ _ fun g z ↦ Subtype.ext <| by
      rw [LinearMap.codRestrict_apply, coe_koszulFactorPermRep_ρ, LinearMap.codRestrict_apply]
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        simp only [map_smul]
        rw [factorPermRep_ρ_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        simp only [Submodule.subtype_apply]
        rw [koszulReindex_tprod_of_sign 𝒢 hsign]
      | add y z hy hz => simp only [map_add, hy, hz]

/-- The underlying tensor of the image of `z` under the inclusion of the tensor power of a piece. -/
@[simp]
theorem coe_koszulFactorPermOfPiece_hom_apply (z : ⨂[k] _ : ι, 𝒢.piece s) :
    ((koszulFactorPermOfPiece 𝒢 hsign).hom z : ⨂[k] _ : ι, M) =
      PiTensorProduct.map (fun _ : ι ↦ (𝒢.piece s).subtype) z :=
  (rfl)

/-- **The projection to the tensor power of a homogeneous piece.** If the `s`-th powers of the signs
of the permutations of `ι` by `G` are trivial in `k`, the projection of `M` to its degree-`s` piece
induces a morphism from the part of total degree `card ι * s` of the tensor power of `M` to the
tensor power of the piece, with the unsigned permutation of the factors. -/
def koszulFactorPermToPiece :
    koszulFactorPermRep G ι 𝒢 (Fintype.card ι * s) ⟶ factorPermRep k G ι (𝒢.piece s) :=
  Rep.ofHom <| (PiTensorProduct.map (fun _ : ι ↦ homogeneousProj 𝒢.piece s) ∘ₗ
    Submodule.subtype _).intertwiningMap_of_isIntertwiningMap _ _ fun g z ↦ by
      -- Both sides are values of linear maps on the whole tensor power of `M`.
      have h : PiTensorProduct.map (fun _ : ι ↦ homogeneousProj 𝒢.piece s) ∘ₗ
            koszulReindex 𝒢 (toPerm g) =
          (factorPermRep k G ι (𝒢.piece s)).ρ g ∘ₗ
            PiTensorProduct.map fun _ : ι ↦ homogeneousProj 𝒢.piece s := by
        refine InternalGrading.piTensorProduct_ext (fun _ ↦ 𝒢) fun q ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
          factorPermRep_ρ_tprod]
        by_cases hq : ∀ i, (q i).1 = s
        · have hx (i : ι) : ((q i).2 : M) ∈ 𝒢.piece s := hq i ▸ (q i).2.property
          rw [koszulReindex_tprod_of_sign 𝒢 hsign g fun i ↦ ⟨(q i).2, hx i⟩,
            PiTensorProduct.map_tprod]
        · -- A factor of another degree is killed on both sides.
          obtain ⟨i, hi⟩ := not_forall.1 hq
          rw [koszulReindex_toPerm_tprod_of_mem 𝒢 g fun i ↦ (q i).2.property, map_smul,
            PiTensorProduct.map_tprod, (PiTensorProduct.tprod k).map_coord_zero (g • i) (by
              rw [inv_smul_smul, homogeneousProj_apply_of_mem_ne _ (q i).2.property hi]), smul_zero]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        Submodule.subtype_apply, coe_koszulFactorPermRep_ρ, ← LinearMap.comp_apply, h,
        LinearMap.comp_apply]

/-- The projection to the tensor power of a piece applies the projection to the piece in every
factor. -/
@[simp]
theorem koszulFactorPermToPiece_hom_apply
    (z : totalDegreePiece ι (fun _ ↦ 𝒢.piece) (Fintype.card ι * s)) :
    (koszulFactorPermToPiece 𝒢 hsign).hom z =
      PiTensorProduct.map (fun _ : ι ↦ homogeneousProj 𝒢.piece s) (z : ⨂[k] _ : ι, M) :=
  (rfl)

private theorem koszulFactorPermToPiece_hom_koszulFactorPermOfPiece_hom
    (z : ⨂[k] _ : ι, 𝒢.piece s) :
    (koszulFactorPermToPiece 𝒢 hsign).hom ((koszulFactorPermOfPiece 𝒢 hsign).hom z) = z := by
  rw [koszulFactorPermToPiece_hom_apply, coe_koszulFactorPermOfPiece_hom_apply,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  simp

/-- The tensor power of a homogeneous piece is a direct summand. -/
@[reassoc (attr := simp)]
theorem koszulFactorPermOfPiece_comp_koszulFactorPermToPiece :
    koszulFactorPermOfPiece 𝒢 hsign ≫ koszulFactorPermToPiece 𝒢 hsign = 𝟙 _ := by
  ext z
  simp only [LinearMap.compMultilinearMap_apply, Representation.IntertwiningMap.coe_toLinearMap]
  rw [Rep.comp_apply, koszulFactorPermToPiece_hom_koszulFactorPermOfPiece_hom, Rep.id_apply]

/-- On the part of multidegree `(s, …, s)`, the projection to the tensor power of the degree-`s`
piece is inverse to the inclusion. -/
theorem koszulFactorPermOfPiece_hom_koszulFactorPermToPiece_hom_of_mem_multidegreePiece
    {p : {p : ι → ℤ // ∑ i, p i = Fintype.card ι * s}} (hp : ∀ i, p.val i = s)
    {v : totalDegreePiece ι (fun _ ↦ 𝒢.piece) (Fintype.card ι * s)}
    (hv : v ∈ multidegreePiece (fun _ : ι ↦ 𝒢.piece) _ p) :
    (koszulFactorPermOfPiece 𝒢 hsign).hom ((koszulFactorPermToPiece 𝒢 hsign).hom v) = v := by
  obtain ⟨p, hp'⟩ := p
  obtain rfl : p = fun _ ↦ s := funext hp
  obtain ⟨y, hy⟩ := (mem_multidegreePiece _).1 hv
  obtain rfl : (koszulFactorPermOfPiece 𝒢 hsign).hom y = v :=
    Subtype.ext ((coe_koszulFactorPermOfPiece_hom_apply 𝒢 hsign y).trans hy)
  exact congrArg (koszulFactorPermOfPiece 𝒢 hsign).hom
    (koszulFactorPermToPiece_hom_koszulFactorPermOfPiece_hom 𝒢 hsign y)

/-- The inclusion of the tensor power of a homogeneous piece is natural in the graded module. -/
@[reassoc]
theorem koszulFactorPermOfPiece_comp_koszulFactorPermMap {N : Type x} [AddCommGroup N] [Module k N]
    {ℋ : InternalGrading k N ℤ} {f : M →ₗ[k] N}
    (hf : LinearMap.IsHomogeneous f 𝒢.piece ℋ.piece 0) :
    koszulFactorPermOfPiece 𝒢 hsign ≫ koszulFactorPermMap G ι hf _ =
      factorPermMap G ι (hf.restrict s) ≫ koszulFactorPermOfPiece ℋ hsign := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, Representation.IntertwiningMap.coe_toLinearMap]
  rw [Rep.comp_apply, Rep.comp_apply, coe_koszulFactorPermMap_hom_apply,
    coe_koszulFactorPermOfPiece_hom_apply, coe_koszulFactorPermOfPiece_hom_apply,
    factorPermMap_hom_apply]
  simp only [PiTensorProduct.map_tprod, Submodule.subtype_apply,
    LinearMap.IsHomogeneous.coe_restrict_apply]

end Piece

/-! ### The diagonal of a basis of a homogeneous piece -/

section Diagonal

variable {k : Type u} (G : Type v) (ι : Type u) {M : Type u} [CommRing k] [Group G] [MulAction G ι]
  [Fintype ι] [LinearOrder ι] [AddCommGroup M] [Module k M] (𝒢 : InternalGrading k M ℤ)
  {J : Type*} {s : ℤ} (c : Basis J k (𝒢.piece s))
  (hsign : ∀ g : G, (((Equiv.Perm.sign (toPerm g : Equiv.Perm ι) ^ s : ℤˣ) : ℤ) : k) = 1)

/-- **The diagonal of a basis of a homogeneous piece.** Let `c` be a basis of the degree-`s` piece
of `M`. If the `s`-th powers of the signs of the permutations of `ι` by `G` are trivial in `k`, then
`c j ↦ ⨂ₜ i, c j` is a morphism from the piece, with the trivial action, to the part of total degree
`card ι * s` of the tensor power. -/
def koszulFactorPermDiagonal :
    Rep.trivial k G (𝒢.piece s) ⟶ koszulFactorPermRep G ι 𝒢 (Fintype.card ι * s) :=
  factorPermDiagonal G ι c ≫ koszulFactorPermOfPiece 𝒢 hsign

/-- The graded diagonal is the ungraded diagonal of the piece, followed by the inclusion. -/
theorem koszulFactorPermDiagonal_def :
    koszulFactorPermDiagonal G ι 𝒢 c hsign =
      factorPermDiagonal G ι c ≫ koszulFactorPermOfPiece 𝒢 hsign :=
  (rfl)

/-- The diagonal sends the basis vector `c j` to the diagonal tensor `⨂ₜ i, c j`. -/
@[simp]
theorem koszulFactorPermDiagonal_hom_basis (j : J) :
    (koszulFactorPermDiagonal G ι 𝒢 c hsign).hom (c j) = tprodConstOfPiece ι 𝒢 (c j) := by
  refine Subtype.ext ?_
  rw [koszulFactorPermDiagonal_def, Rep.comp_apply, factorPermDiagonal_hom_basis,
    coe_koszulFactorPermOfPiece_hom_apply, PiTensorProduct.map_tprod, coe_tprodConstOfPiece]
  simp only [Submodule.subtype_apply]

end Diagonal

end TauCeti
