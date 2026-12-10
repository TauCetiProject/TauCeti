/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
public import TauCeti.GroupTheory.GroupExtension.KerCoinvariants
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Integral bar transgression for a group quotient

For a surjective group homomorphism `q : E →* G` with kernel `N`, the integral bar
transgression sends a class in `H₂(G, ℤ)` to `N / [E, N]`. It takes the **positive**
boundary of a lifted bar chain, and reads a difference `[a] - [b]` over the same
element of `G` as the class of `a / b`. In particular, the ordered torus cycle
`[g | h] - [h | g]` maps to the inverse commutator of lifts.

The construction uses Mathlib's `groupHomology.d₂₁` and `groupHomology.H2π` and the
ordered cycle in `TauCeti.groupHomology.homologicalCommutator`. This is the positive
connecting-map convention for the integral low-degree sequence of a group extension.
See Clara Löh, *Group Cohomology*, Theorem 3.2.18.
-/

public section

open CategoryTheory Finsupp Function Subgroup _root_.groupHomology
open scoped commutatorElement

namespace TauCeti.groupHomology

open MonoidHom.KerCoinvariants

variable {E G : Type} [Group E] [Group G] {q : E →* G}

private abbrev trivialInt (G : Type) [Group G] := Rep.trivial ℤ G ℤ

private noncomputable def sectionDiff (q : E →* G) (x : E) : q.ker :=
  ⟨x / invFun q (q x), by simp [apply_invFun_apply]⟩

private noncomputable def sectionChain (q : E →* G) :
    (E →₀ ℤ) →ₗ[ℤ] Additive q.KerCoinvariants :=
  Finsupp.linearCombination ℤ (fun x ↦ Additive.ofMul (mk q (sectionDiff q x)))

private theorem sectionChain_single (q : E →* G) (x : E) (n : ℤ) :
    sectionChain q (single x n) = n • Additive.ofMul (mk q (sectionDiff q x)) := by
  simp [sectionChain]

private def equalImageDiff {x y : E} (h : q x = q y) : q.ker :=
  ⟨x / y, by simp [div_eq_mul_inv, h]⟩

private theorem sectionChain_single_sub (q : E →* G)
    {x y : E} (h : q x = q y) :
    sectionChain q (single x 1 - single y 1) = Additive.ofMul (mk q (equalImageDiff h)) := by
  rw [map_sub, sectionChain_single, sectionChain_single, one_smul, one_smul,
    ← ofMul_div, ← map_div]
  exact congrArg (fun k ↦ Additive.ofMul (mk q k)) (Subtype.ext (by
    simp [sectionDiff, equalImageDiff, h, div_eq_mul_inv, mul_assoc]))

private theorem sectionDiff_mul (q : E →* G) (x y : E) :
    mk q (sectionDiff q (x * y)) =
      mk q (sectionDiff q x) * mk q (sectionDiff q y) *
        mk q (sectionDiff q (invFun q (q x) * invFun q (q y))) := by
  apply toQuotient_injective q
  let m : E →* (E ⧸ ⁅(⊤ : Subgroup E), q.ker⁆) := QuotientGroup.mk' _
  have hcomm := commute_mk_toQuotient q (invFun q (q x)) (sectionDiff q y)
  rw [toQuotient_mk] at hcomm
  have hc : m (invFun q (q x)) * (m y / m (invFun q (q y))) =
      (m y / m (invFun q (q y))) * m (invFun q (q x)) := by
    simpa only [m, sectionDiff, map_div] using hcomm.eq
  simp only [map_mul (toQuotient q), toQuotient_mk]
  -- Use the quotient homomorphism to expand each kernel factor.
  change m (sectionDiff q (x * y) : E) =
    m (sectionDiff q x : E) * m (sectionDiff q y : E) *
      m (sectionDiff q (invFun q (q x) * invFun q (q y)) : E)
  simp only [sectionDiff, map_div, map_mul, apply_invFun_apply]
  calc
    _ = (m x / m (invFun q (q x))) * (m (invFun q (q x)) * (m y / m (invFun q (q y)))) *
        m (invFun q (q y)) / m (invFun q (q x * q y)) := by simp [div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [hc]; simp [div_eq_mul_inv, mul_assoc]

private noncomputable def boundaryChain (q : E →* G) :
    (G × G →₀ ℤ) →ₗ[ℤ] Additive q.KerCoinvariants :=
  Finsupp.linearCombination ℤ
    (fun g ↦ -Additive.ofMul (mk q (sectionDiff q (invFun q g.1 * invFun q g.2))))

private theorem d₂₁_trivialInt_single (x y : E) (n : ℤ) :
    (d₂₁ (trivialInt E)).hom (single (x, y) n) =
      single y n - single (x * y) n + single x n := by
  simpa only [Representation.isTrivial_apply] using d₂₁_single (A := trivialInt E) (x, y) n

private theorem sectionChain_comp_d₂₁ (q : E →* G) :
    (sectionChain q).comp (d₂₁ (trivialInt E)).hom =
      (boundaryChain q).comp (lmapDomain ℤ ℤ (Prod.map q q)) := by
  apply Finsupp.lhom_ext
  intro ⟨x, y⟩ n
  rw [LinearMap.comp_apply, d₂₁_trivialInt_single x y n]
  simp only [map_sub, map_add, LinearMap.comp_apply,
    sectionChain_single, sectionDiff_mul q x y, ofMul_mul, lmapDomain_apply, mapDomain_single,
    boundaryChain, linearCombination_single, Prod.map_apply, smul_add, smul_neg]
  abel

private abbrev trivialCoeff (q : E →* G) :
    trivialInt E ⟶ Rep.res q (trivialInt G) := 𝟙 (Rep.res q (trivialInt G))

private theorem mapDomain_d₂₁ (q : E →* G) (w : E × E →₀ ℤ) :
    mapDomain q (d₂₁ (trivialInt E) w) =
      d₂₁ (trivialInt G) (mapDomain (Prod.map q q) w) := by
  have hc := congr($((mapShortComplexH2 q (trivialCoeff q)).comm₂₃.symm) w)
  -- With identity coefficients the chain map only changes the basis indices.
  change mapRange id rfl (mapDomain q (d₂₁ (trivialInt E) w)) =
    d₂₁ (trivialInt G) (mapRange id rfl (mapDomain (Prod.map q q) w)) at hc
  simpa only [mapRange_id] using hc

private theorem mapDomain_d₃₂ (q : E →* G) (w : E × E × E →₀ ℤ) :
    mapDomain (Prod.map q q) (d₃₂ (trivialInt E) w) =
      d₃₂ (trivialInt G) (mapDomain (Prod.map q (Prod.map q q)) w) := by
  have hc := congr($((mapShortComplexH2 q (trivialCoeff q)).comm₁₂.symm) w)
  -- As in degree two, the coefficient part of the chain map is the identity.
  change mapRange id rfl (mapDomain (Prod.map q q) (d₃₂ (trivialInt E) w)) =
    d₃₂ (trivialInt G) (mapRange id rfl (mapDomain (Prod.map q (Prod.map q q)) w)) at hc
  simpa only [mapRange_id] using hc

private theorem boundaryChain_d₃₂ (hq : Surjective q)
    (w : G × G × G →₀ ℤ) : boundaryChain q (d₃₂ (trivialInt G) w) = 0 := by
  obtain ⟨v, rfl⟩ := mapDomain_surjective (hq.prodMap (hq.prodMap hq)) w
  rw [← mapDomain_d₃₂]
  have h := LinearMap.congr_fun (sectionChain_comp_d₂₁ q) (d₃₂ (trivialInt E) v)
  have hv : (d₂₁ (trivialInt E)).hom (d₃₂ (trivialInt E) v) = 0 := by
    exact congr($(d₃₂_comp_d₂₁ (trivialInt E)) v)
  simpa only [LinearMap.comp_apply, lmapDomain_apply, hv, map_zero] using h.symm

private theorem boundaryChain_ker (hq : Surjective q) :
    LinearMap.ker (H2π (trivialInt G)).hom ≤
      LinearMap.ker ((boundaryChain q).comp (cycles₂ (trivialInt G)).subtype) := by
  intro z hz
  obtain ⟨w, hw⟩ := (H2π_eq_zero_iff z).mp hz
  simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hw] using
    boundaryChain_d₃₂ hq w

/-- The integral transgression of a surjection `q`. It evaluates a positively lifted boundary
in the coinvariants of the kernel. See `barTransgression_H2π_of_lift` for the evaluation law. -/
noncomputable def barTransgression (hq : Surjective q) :
    H2 (Rep.trivial ℤ G ℤ) →ₗ[ℤ] Additive q.KerCoinvariants :=
  ((H2π (trivialInt G)).hom.liftOfSurjective
    ((ModuleCat.epi_iff_surjective _).mp inferInstance))
    ⟨_, boundaryChain_ker hq⟩

/-- The map reading relative integral bar 1-chains in the coinvariants of the kernel.
It evaluates a difference `[x] - [y]` with `q x = q y` as the class of `x / y`. -/
noncomputable def barKernelToCoinvariants (q : E →* G) :
    LinearMap.ker (lmapDomain ℤ ℤ q) →ₗ[ℤ] Additive q.KerCoinvariants :=
  (sectionChain q).comp (LinearMap.ker (lmapDomain ℤ ℤ q)).subtype

/-- A difference of two 1-chains in one fiber maps to the class of their quotient. -/
theorem barKernelToCoinvariants_single_sub (q : E →* G) {x y : E}
    (h : q x = q y) :
    barKernelToCoinvariants q
      ⟨single x 1 - single y 1, by
        simp [LinearMap.mem_ker, mapDomain_sub, h]⟩ =
        Additive.ofMul (mk q ⟨x / y, by simp [h]⟩) :=
  sectionChain_single_sub q h

/-- The boundary of a 2-chain lifting a cycle lies in the relative 1-chains. -/
theorem d₂₁_mem_ker_lmapDomain {z : cycles₂ (Rep.trivial ℤ G ℤ)} {w : E × E →₀ ℤ}
    (hw : mapDomain (Prod.map q q) w = z.val) :
    d₂₁ (Rep.trivial ℤ E ℤ) w ∈ LinearMap.ker (lmapDomain ℤ ℤ q) := by
  rw [LinearMap.mem_ker, lmapDomain_apply, mapDomain_d₂₁, hw]
  exact z.property

/-- Transgression is the positive boundary of any lift of a bar 2-cycle, evaluated as a
relative bar 1-chain. -/
theorem barTransgression_H2π_of_lift (hq : Surjective q)
    (z : cycles₂ (Rep.trivial ℤ G ℤ)) (w : E × E →₀ ℤ)
    (hw : mapDomain (Prod.map q q) w = z.val) :
    barTransgression hq (H2π _ z) =
      barKernelToCoinvariants q ⟨d₂₁ (Rep.trivial ℤ E ℤ) w, d₂₁_mem_ker_lmapDomain hw⟩ := by
  rw [barTransgression, LinearMap.equivOfSurjective_apply]
  -- Both the quotient lift and the relative-chain map use the same chosen section.
  change boundaryChain q z.val =
    sectionChain q (d₂₁ (trivialInt E) w)
  rw [← hw]
  exact (LinearMap.congr_fun (sectionChain_comp_d₂₁ q) w).symm

/-- The transgression of the ordered bar torus class of `q x, q y` is represented by
`[x, y]⁻¹`, with commutator convention `[x, y] = xyx⁻¹y⁻¹`. -/
theorem barTransgression_homologicalCommutator (hq : Surjective q) (x y : E)
    (h : Commute (q x) (q y)) :
    barTransgression hq (homologicalCommutator ℤ h) =
      Additive.ofMul (mk q ⟨⁅x, y⁆⁻¹, by
        simp [map_commutatorElement, h.symm.commutator_eq]⟩) := by
  let w : E × E →₀ ℤ := single (x, y) 1 - single (y, x) 1
  let z : cycles₂ (trivialInt G) :=
    ⟨single (q x, q y) 1 - single (q y, q x) 1, single_sub_single_mem_cycles₂ h 1⟩
  have hw : mapDomain (Prod.map q q) w = z.val := by
    simp [w, z, mapDomain_sub]
  have hd : (d₂₁ (trivialInt E)).hom w = single (y * x) 1 - single (x * y) 1 := by
    dsimp only [w]
    rw [map_sub, d₂₁_trivialInt_single x y 1, d₂₁_trivialInt_single y x 1]
    abel
  rw [← H2π_eq_homologicalCommutator h z rfl, barTransgression_H2π_of_lift hq z w hw]
  have hxy : q (y * x) = q (x * y) := by simpa using h.eq.symm
  have hrel : (⟨d₂₁ (trivialInt E) w, d₂₁_mem_ker_lmapDomain hw⟩ :
      LinearMap.ker (lmapDomain ℤ ℤ q)) =
        ⟨single (y * x) 1 - single (x * y) 1, by
          simp [LinearMap.mem_ker, mapDomain_sub, hxy]⟩ := Subtype.ext hd
  rw [hrel, barKernelToCoinvariants_single_sub q hxy]
  simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]

section Naturality

variable {E' G' : Type} [Group E'] [Group G'] {q' : E' →* G'}
variable (f : E →* E') (g : G →* G') (h : q'.comp f = g.comp q)

private theorem sectionChain_mapDomain
    (w : E →₀ ℤ) (hw : mapDomain q w = 0) :
    sectionChain q' (mapDomain f w) =
      (MonoidHom.KerCoinvariants.map f g h).toAdditive
        (sectionChain q w) := by
  let L := (sectionChain q').comp (lmapDomain ℤ ℤ f)
  let R := (MonoidHom.KerCoinvariants.map f g h).toAdditive.toIntLinearMap.comp (sectionChain q)
  have hfactor : L - R = (L - R).comp ((lmapDomain ℤ ℤ (invFun q)).comp (lmapDomain ℤ ℤ q)) := by
    refine Finsupp.basisSingleOne.ext fun x ↦ ?_
    have hxy : q x = q (invFun q (q x)) := apply_invFun_apply.symm
    have hfxy : q' (f x) = q' (f (invFun q (q x))) := by
      simpa only [MonoidHom.comp_apply] using
        (DFunLike.congr_fun h x).trans ((congrArg g hxy).trans (DFunLike.congr_fun h _).symm)
    have he : (L - R) (single x 1 - single (invFun q (q x)) 1) = 0 := by
      simp only [L, R, LinearMap.sub_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_sub,
        mapDomain_single, sectionChain_single_sub q hxy, sectionChain_single_sub q' hfxy,
        AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul,
        MonoidHom.KerCoinvariants.map_mk, equalImageDiff, map_div, sub_self]
    rw [map_sub, sub_eq_zero] at he
    simpa only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
      lmapDomain_apply, mapDomain_single] using he
  have hz := LinearMap.congr_fun hfactor w
  simpa only [L, R, LinearMap.comp_apply, lmapDomain_apply, hw, map_zero, LinearMap.sub_apply,
    AddMonoidHom.coe_toIntLinearMap, sub_zero, sub_eq_zero] using hz

/-- The transgression commutes with maps of group quotients. On the base this is the
ordinary degree-two homology map with identity on the integral coefficients. -/
theorem barTransgression_naturality (hq : Surjective q) (hq' : Surjective q')
    (v : H2 (Rep.trivial ℤ G ℤ)) :
    barTransgression hq'
      (_root_.groupHomology.map g (𝟙 (Rep.res g (Rep.trivial ℤ G' ℤ))) 2 v) =
      (MonoidHom.KerCoinvariants.map f g h).toAdditive (barTransgression hq v) := by
  induction v using H2_induction_on with
  | h z =>
    -- Fix the source and target representations of the identity coefficient map for rewriting.
    change barTransgression hq' (_root_.groupHomology.map g (trivialCoeff g) 2 (H2π _ z)) = _
    rw [H2π_comp_map_apply]
    obtain ⟨w, hw⟩ := mapDomain_surjective (hq.prodMap hq) z.val
    have hcomp : Prod.map q' q' ∘ Prod.map f f = Prod.map g g ∘ Prod.map q q := by
      funext p
      exact Prod.ext (DFunLike.congr_fun h p.1) (DFunLike.congr_fun h p.2)
    have hw' : mapDomain (Prod.map q' q') (mapDomain (Prod.map f f) w) =
        (mapCycles₂ g (trivialCoeff g) z).val := by
      rw [coe_mapCycles₂]
      -- The map on cycles is entrywise on the pair of indices, with identity coefficients.
      change mapDomain (Prod.map q' q') (mapDomain (Prod.map f f) w) =
        mapRange id rfl (mapDomain (Prod.map g g) z.val)
      rw [mapRange_id, ← mapDomain_comp, hcomp, mapDomain_comp, hw]
    rw [barTransgression_H2π_of_lift hq' _ _ hw', barTransgression_H2π_of_lift hq z w hw]
    -- After evaluation on the lifted cycles, both sides concern their relative boundaries.
    change sectionChain q'
      (d₂₁ (trivialInt E') (mapDomain (Prod.map f f) w)) =
        (MonoidHom.KerCoinvariants.map f g h).toAdditive
          (sectionChain q (d₂₁ (trivialInt E) w))
    rw [← mapDomain_d₂₁]
    exact sectionChain_mapDomain f g h _ (d₂₁_mem_ker_lmapDomain hw)

end Naturality

end TauCeti.groupHomology
