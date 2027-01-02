/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# The algebra of Hecke functions

Let `G` be a group, `K : Subgroup G` and `A` a commutative semiring. The Hecke functions
`f : G → A` (`Subgroup.IsHeckeFunction`: left and right `K`-invariant, supported on finitely many
left cosets `g K`) form an associative `A`-algebra `Subgroup.HeckeFunctionAlgebra K A` under the
Hecke convolution `(f * f') x = ∑ᶠ q : G ⧸ K, f q.out * f' (q.out⁻¹ * x)`, with unit the indicator
function of `K`. No finiteness of the double cosets `K g K` is assumed: for `GL_n` over a valuation
ring that is not the ring of integers of a local field, a double coset need not be a finite union
of left cosets.

* `Subgroup.finsum_heckeConv_apply_mul_out`: the sum of a Hecke convolution `f * f'` over a
  translate of a subgroup, in terms of the sums of `f'` over translates.
* `Subgroup.IsHeckeFunction.heckeConv_assoc`: Hecke convolution is associative on Hecke functions.
* `Subgroup.HeckeFunctionAlgebra`: the `A`-algebra of Hecke functions, with support bounds
  `Subgroup.HeckeFunctionAlgebra.support_mul_subset` and
  `Subgroup.HeckeFunctionAlgebra.support_pow_subset`.
* `Subgroup.HeckeFunctionAlgebra.finite_support_apply_mul_out`: on a translate `g H` of a subgroup
  `H`, a Hecke function is supported on finitely many cosets of `H ∩ K`, and
  `Subgroup.HeckeFunctionAlgebra.apply_mul_out_subgroupOf`: its values there can be computed at any
  representatives of these cosets. Its sum over `g H` does not change when `g` is multiplied on the
  right by an element of `K` that normalizes `H`
  (`Subgroup.HeckeFunctionAlgebra.finsum_apply_mul_mul_out_of_mem_normalizer`).
* `Subgroup.HeckeFunctionAlgebra.finsum_mul_eq_finsum_finsum_mul`: suppose that the left cosets of
  `K` are indexed by pairs of an index `i` and a coset `n` of `H ∩ K` in `H`, through `t i * n`.
  Then the sum over `G ⧸ K` of `f` times a function that depends only on `i` is a sum over `i` of
  sums of `f` over `t i H`. The Iwasawa decomposition gives such an indexing for the integral points
  `K` of a split reductive group over a discretely valued field, with `H` the unipotent radical of a
  Borel subgroup and `t i` in a split maximal torus.
* `Representation.heckeAction`: for a representation `π` of `G` on an `A`-module `W`, the
  `A`-algebra homomorphism from `Subgroup.HeckeFunctionAlgebra K A` to the endomorphisms of the
  `K`-fixed vectors `weightSpace (π.comp K.subtype) 1` of `π`, sending `f` to the Hecke operator
  `v ↦ ∑ᶠ q : G ⧸ K, f q.out • π q.out v`. So `T_{f * f'} = T_f ∘ T_{f'}`
  (`Subgroup.HeckeFunctionAlgebra.heckeOp_mul`) and `T_1 = id`.
* `Representation.IntertwiningMap.apply_heckeOp`: intertwining maps commute with the operators of
  Hecke functions.
* `Representation.coeff_heckeOp_ofMulAction_single_mk_one`: on the representation of `G` by left
  translations on `A[G ⧸ K]`, the Hecke operator of `f` sends the basis vector of the coset `K` to
  the element with coefficients `q ↦ f q.out`; so a Hecke function is recovered from its operator.
* `Representation.forall_heckeOperator_mapsTo_weightSpace_iff`: for `f` right `K`-invariant and
  supported on finitely many left cosets, a subgroup `K'` and a character `χ' : K' →* A`, the Hecke
  operator of `f` maps `K`-fixed vectors to vectors on which `K'` acts by `χ'`, in every
  representation, if and only if `χ'(k) f(k g) = f(g)` for `k ∈ K'`; already in `A[G ⧸ K]` alone
  (`Representation.heckeOperator_ofMulAction_mapsTo_weightSpace_iff`).
* `Subgroup.HeckeFunctionAlgebra.commute_iff_heckeOp_ofMulAction_comm`,
  `Subgroup.HeckeFunctionAlgebra.commute_iff_forall_heckeOp_comm`: two Hecke functions commute if
  and only if their Hecke operators commute on the `K`-fixed vectors of every representation, and if
  and only if they commute on the basis vector of the coset `K` in `A[G ⧸ K]`.
* `Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset`: Gelfand's trick, in the form that
  any two Hecke functions commute when an automorphism `τ` of `G` sends every `g⁻¹` into `K g K`.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Ch. 3, §3.1.
* The "only if" direction of `Representation.heckeOperator_ofMulAction_mapsTo_weightSpace_iff` is
  adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean`
  (`New.Variety.heckeCosetFn_conjAtSplit_mul`).
-/

public section

noncomputable section

open MonoidAlgebra

universe u v

variable {G : Type u} {A : Type v} {W : Type*} [Group G] [CommSemiring A] [AddCommMonoid W]
  [Module A W]

/-! ### Hecke operators on the left translations of `A[G ⧸ K]` -/

section Translation

variable {K : Subgroup G}

/-- On the representation of `G` by left translations on `A[G ⧸ K]`, the Hecke operator of a
function `f` supported on finitely many left cosets sends the basis vector of the coset `K` to the
element whose coefficient at `q : G ⧸ K` is `f q.out`. -/
theorem Representation.coeff_heckeOp_ofMulAction_single_mk_one {f : G → A}
    (hf : {q : G ⧸ K | f q.out ≠ 0}.Finite) (q : G ⧸ K) :
    ((Representation.ofMulAction A G (G ⧸ K)).heckeOp K f (single ((1 : G) : G ⧸ K) 1)).coeff
      q = f q.out := by
  have hterm (r : G ⧸ K) : f r.out • Representation.ofMulAction A G (G ⧸ K) r.out
      (single ((1 : G) : G ⧸ K) 1) = single r (f r.out) := by
    simp [MulAction.Quotient.smul_mk]
  have hfin : (Function.support fun r : G ⧸ K ↦ single r (f r.out)).Finite :=
    hf.subset fun r hr h0 ↦ hr (by dsimp only; rw [h0, single_zero])
  -- `map_finsum` for the additive map `x ↦ x.coeff q`, which is the composite of
  -- `coeffAddEquiv` and `FunLike.evalAddMonoidHom _ q` by definition.
  have hsum : (∑ᶠ r : G ⧸ K, single r (f r.out)).coeff q =
      ∑ᶠ r : G ⧸ K, (single r (f r.out)).coeff q :=
    map_finsum ((FunLike.evalAddMonoidHom _ q).comp
      (coeffAddEquiv : A[G ⧸ K] ≃+ (G ⧸ K →₀ A)).toAddMonoidHom) hfin
  rw [heckeOp_def, finsum_congr hterm, hsum,
    finsum_eq_single (fun r ↦ (single r (f r.out)).coeff q) q fun r hr ↦ by
      rw [coeff_single, Finsupp.single_eq_of_ne' hr], coeff_single, Finsupp.single_eq_same]

/-- A right `K`-invariant function supported on finitely many left cosets of `K` is determined
by the image under its Hecke operator of the basis vector of the coset `K` in `A[G ⧸ K]`. -/
theorem Representation.eq_of_heckeOp_ofMulAction_single_mk_one_eq {f f' : G → A}
    (hf : {q : G ⧸ K | f q.out ≠ 0}.Finite) (hf_right : ∀ g : G, ∀ k ∈ K, f (g * k) = f g)
    (hf' : {q : G ⧸ K | f' q.out ≠ 0}.Finite) (hf'_right : ∀ g : G, ∀ k ∈ K, f' (g * k) = f' g)
    (h : (Representation.ofMulAction A G (G ⧸ K)).heckeOp K f (single ((1 : G) : G ⧸ K) 1) =
      (Representation.ofMulAction A G (G ⧸ K)).heckeOp K f' (single ((1 : G) : G ⧸ K) 1)) :
    f = f' := by
  funext x
  obtain ⟨⟨k, hk⟩, hx⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [← hf_right x k hk, ← hf'_right x k hk, ← hx,
    ← coeff_heckeOp_ofMulAction_single_mk_one hf, ← coeff_heckeOp_ofMulAction_single_mk_one hf', h]

/-- On the representation of `G` by left translations on `A[G ⧸ K]`, the Hecke operator of a right
`K`-invariant `f`, nonzero at the representatives of only finitely many left cosets of `K`, maps
`K`-fixed vectors to vectors on which a subgroup `K'` acts by a character `χ' : K' →* A` if and
only if `χ'(k) f(k g) = f(g)` for all `k ∈ K'` and `g ∈ G`. -/
theorem Representation.heckeOperator_ofMulAction_mapsTo_weightSpace_iff {f : G → A}
    (hf : ∀ g : G, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) {K' : Subgroup G}
    {χ' : K' →* A} :
    Set.MapsTo ((Representation.ofMulAction A G (G ⧸ K)).heckeOperator K f)
      (weightSpace ((Representation.ofMulAction A G (G ⧸ K)).comp K.subtype) 1)
      (weightSpace ((Representation.ofMulAction A G (G ⧸ K)).comp K'.subtype) χ') ↔
      ∀ (k : K') g, χ' k * f (k * g) = f g := by
  refine ⟨fun h k g ↦ ?_, fun h _ hv ↦ heckeOperator_apply_mem_weightSpace hf h hv⟩
  have he := single_one_mem_weightSpace_ofMulAction A K
  have hfk := QuotientGroup.finite_support_comp_inv_mul hf hf_fin (k : G)
  -- `π k` sends `π(f) e` both to `π(f (k⁻¹ ·)) e` and to `π(χ'(k) • f) e`
  have h_eq := mem_weightSpace.mp (h he) k
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← heckeOperator_apply_comp_inv_mul hf he,
    heckeOperator_apply_eq_heckeOp _ hfk, heckeOperator_apply_eq_heckeOp _ hf_fin,
    ← heckeOp_smul_left _ hf_fin] at h_eq
  -- so `f (k⁻¹ ·) = χ'(k) • f`, since the image of `e` determines a right `K`-invariant function
  have h_fun := eq_of_heckeOp_ofMulAction_single_mk_one_eq (f' := χ' k • f) hfk
    (fun x l hl ↦ by rw [← mul_assoc, hf _ l hl])
    (hf_fin.subset (Function.support_const_smul_subset (χ' k) fun q : G ⧸ K ↦ f q.out))
    (fun x l hl ↦ by rw [Pi.smul_apply, Pi.smul_apply, hf x l hl]) h_eq
  simpa using (congrFun h_fun (k * g)).symm

/-- **Hecke operators with values in a level space.** The Hecke operator of a right `K`-invariant
`f`, nonzero at the representatives of only finitely many left cosets of `K`, maps `K`-fixed
vectors to vectors on which a subgroup `K'` acts by a character `χ' : K' →* A`, in every
representation of `G` on an `A`-module in the universe of `A[G ⧸ K]`, if and only if
`χ'(k) f(k g) = f(g)` for all `k ∈ K'` and `g ∈ G`. -/
theorem Representation.forall_heckeOperator_mapsTo_weightSpace_iff {f : G → A}
    (hf : ∀ g : G, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) {K' : Subgroup G}
    {χ' : K' →* A} :
    (∀ (W : Type (max u v)) [AddCommMonoid W] [Module A W] (ρ : Representation A G W),
      Set.MapsTo (ρ.heckeOperator K f) (weightSpace (ρ.comp K.subtype) 1)
        (weightSpace (ρ.comp K'.subtype) χ')) ↔
      ∀ (k : K') g, χ' k * f (k * g) = f g :=
  ⟨fun h ↦ (heckeOperator_ofMulAction_mapsTo_weightSpace_iff hf hf_fin).mp (h _ _),
    fun h _ _ _ _ _ hv ↦ heckeOperator_apply_mem_weightSpace hf h hv⟩

end Translation

/-! ### Sums over translates and associativity of Hecke convolution -/

/-- The sum of a Hecke convolution `f * f'` over a translate `g H`, modulo `H ∩ K`, in terms of the
sums of `f'` over translates of `H`, for functions `f` and `f'` supported on finitely many left
cosets of `K` such that `f'` is right `K`-invariant. -/
theorem Subgroup.finsum_heckeConv_apply_mul_out {K : Subgroup G} {f f' : G → A}
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite)
    (hf' : ∀ g, ∀ k ∈ K, f' (g * k) = f' g)
    (hf'_fin : (Function.support fun q : G ⧸ K ↦ f' q.out).Finite) (H : Subgroup G) (g : G) :
    ∑ᶠ u : H ⧸ K.subgroupOf H, K.heckeConv f f' (g * u.out) =
      ∑ᶠ q : G ⧸ K, f q.out * ∑ᶠ u : H ⧸ K.subgroupOf H, f' (q.out⁻¹ * g * u.out) := by
  have hfin' := Subgroup.finite_support_apply_mul_out hf' hf'_fin H
  have hsupp (F : G ⧸ K → A) : (Function.support fun q : G ⧸ K ↦ f q.out * F q) ⊆
      hf_fin.toFinset := fun q hq ↦ by simpa using left_ne_zero_of_mul hq
  simp only [heckeConv_def, finsum_eq_sum_of_support_subset _ (hsupp _), ← mul_assoc]
  rw [finsum_sum_comm _ _ fun q _ ↦ (hfin' _).subset fun u hu ↦ right_ne_zero_of_mul hu]
  exact Finset.sum_congr rfl fun q _ ↦ (mul_finsum' _ _ (hfin' _)).symm

/-- Hecke convolution is associative on Hecke functions. -/
theorem Subgroup.IsHeckeFunction.heckeConv_assoc {K : Subgroup G} {f₁ f₂ f₃ : G → A}
    (hf₁ : K.IsHeckeFunction f₁) (hf₂ : K.IsHeckeFunction f₂) (hf₃ : K.IsHeckeFunction f₃) :
    K.heckeConv (K.heckeConv f₁ f₂) f₃ = K.heckeConv f₁ (K.heckeConv f₂ f₃) := by
  set π := Representation.ofMulAction A G (G ⧸ K)
  have hv : ∀ k ∈ K, π k (single ((1 : G) : G ⧸ K) 1) = single ((1 : G) : G ⧸ K) 1 :=
    fun _ hk ↦ Representation.mem_stabilizer.1
      (Representation.le_stabilizer_ofMulAction_single_one A K hk)
  have h₁₂₃ := (hf₁.heckeConv hf₂).heckeConv hf₃
  have h₁₂₃' := hf₁.heckeConv (hf₂.heckeConv hf₃)
  refine Representation.eq_of_heckeOp_ofMulAction_single_mk_one_eq h₁₂₃.finite_support
    (fun g _ hk ↦ h₁₂₃.mul_right g hk) h₁₂₃'.finite_support
    (fun g _ hk ↦ h₁₂₃'.mul_right g hk) ?_
  rw [← hf₃.heckeOp_comp (hf₁.heckeConv hf₂) hv,
    ← hf₂.heckeOp_comp hf₁ fun _ hk ↦ π.heckeOp_mem_fixed hf₃ hv hk,
    ← (hf₂.heckeConv hf₃).heckeOp_comp hf₁ hv, ← hf₃.heckeOp_comp hf₂ hv]

/-! ### The algebra of Hecke functions -/

/-- The **algebra of Hecke functions** `𝓗(G, K; A)` of a subgroup `K` of a group `G` over a
commutative semiring `A`: the functions `G → A` that are left and right `K`-invariant and
supported on finitely many left cosets of `K`, with multiplication the Hecke convolution
`Subgroup.heckeConv` and unit the indicator function of `K`. -/
structure Subgroup.HeckeFunctionAlgebra (K : Subgroup G) (A : Type*) [CommSemiring A] where
  /-- The underlying function of a Hecke function. -/
  toFun : G → A
  isHeckeFunction' : K.IsHeckeFunction toFun

namespace Subgroup.HeckeFunctionAlgebra

variable {K : Subgroup G}

instance : FunLike (K.HeckeFunctionAlgebra A) G A where
  coe := toFun
  coe_injective f f' h := by cases f; cases f'; congr

@[simp] theorem toFun_eq_coe (f : K.HeckeFunctionAlgebra A) : f.toFun = ⇑f := (rfl)

@[simp] theorem coe_mk (f : G → A) (hf : K.IsHeckeFunction f) :
    ⇑(⟨f, hf⟩ : K.HeckeFunctionAlgebra A) = f :=
  (rfl)

@[ext] theorem ext {f f' : K.HeckeFunctionAlgebra A} (h : ∀ x, f x = f' x) : f = f' :=
  DFunLike.ext _ _ h

/-- The underlying function of an element of `Subgroup.HeckeFunctionAlgebra K A` is a Hecke
function. -/
theorem isHeckeFunction (f : K.HeckeFunctionAlgebra A) : K.IsHeckeFunction f :=
  f.isHeckeFunction'

/-- The value of a Hecke function at the chosen representative of `x K` is its value at `x`. -/
@[simp] theorem apply_out (f : K.HeckeFunctionAlgebra A) (x : G) : f (x : G ⧸ K).out = f x := by
  simpa only [one_mul] using f.isHeckeFunction.apply_mul_out 1 x

/-- For a Hecke function `f` of level `K` and a subgroup `H`, the value of `f` at `g * h` for
`h : H` depends only on the coset of `h` in `H ⧸ (H ∩ K)`: it can be computed at the chosen
representative of that coset. -/
@[simp] theorem apply_mul_out_subgroupOf (f : K.HeckeFunctionAlgebra A) (H : Subgroup G) (g : G)
    (h : H) : f (g * ((h : H ⧸ K.subgroupOf H).out : G)) = f (g * h) :=
  QuotientGroup.apply_out_mk (f := fun x : H ↦ f (g * x)) (fun x k hk ↦ by
    rw [Subgroup.coe_mul, ← mul_assoc,
      f.isHeckeFunction.mul_right _ (Subgroup.mem_subgroupOf.1 hk)]) h

/-- For a Hecke function `f` of level `K`, a subgroup `H` and `g : G`, only finitely many cosets of
`H ∩ K` in `H` contribute to the sum of `f (g * h)` over `h ∈ H ⧸ (H ∩ K)`. -/
theorem finite_support_apply_mul_out (f : K.HeckeFunctionAlgebra A) (H : Subgroup G) (g : G) :
    (Function.support fun h : H ⧸ K.subgroupOf H ↦ f (g * (h.out : G))).Finite :=
  Subgroup.finite_support_apply_mul_out (fun x _ hk ↦ f.isHeckeFunction.mul_right x hk)
    f.isHeckeFunction.finite_support H g

/-- The sum of a Hecke function of level `K` over `g H`, modulo `H ∩ K`, does not change when `g` is
multiplied on the right by an element of `K` that normalizes `H`. -/
theorem finsum_apply_mul_mul_out_of_mem_normalizer (f : K.HeckeFunctionAlgebra A)
    {H : Subgroup G} (g : G) {k : G} (hk : k ∈ K) (hkH : k ∈ Subgroup.normalizer (H : Set G)) :
    ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * k * u.out) = ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * u.out) :=
  Subgroup.finsum_apply_mul_mul_out_of_mem_normalizer
    (fun x _ hk ↦ f.isHeckeFunction.mul_right x hk) g hk hkH

/-- **Summation of a Hecke function through its constant terms.** Let the left cosets of `K` be
indexed by pairs of an index `i` and a coset `n` of `K ∩ H` in `H`, through `t i * n`, and let `w`
be a function on `G` with the value `c i` on `t i H K`. The sum of `f * w` over the left cosets of
`K` is the sum over `i` of `c i` times the constant term of `f` along `H` at `t i`. -/
theorem finsum_mul_eq_finsum_finsum_mul (f : K.HeckeFunctionAlgebra A) {H : Subgroup G} {ι : Type*}
    {t : ι → G} (ht : Function.Bijective fun p : ι × (H ⧸ K.subgroupOf H) ↦
      ((t p.1 * (p.2.out : G) : G) : G ⧸ K)) {w : G → A} {c : ι → A}
    (hw : ∀ i, ∀ n ∈ H, ∀ k ∈ K, w (t i * n * k) = c i) :
    ∑ᶠ q : G ⧸ K, f q.out * w q.out =
      ∑ᶠ i, (∑ᶠ n : H ⧸ K.subgroupOf H, f (t i * (n.out : G))) * c i := by
  have hfin : (Function.support fun q : G ⧸ K ↦ f q.out * w q.out).Finite :=
    f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
  rw [← finsum_comp _ ht, finsum_curry _ (hfin.preimage ht.injective.injOn)]
  refine finsum_congr fun i ↦ ?_
  rw [finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)]
  refine finsum_congr fun n ↦ ?_
  obtain ⟨⟨k, hk⟩, hq⟩ := QuotientGroup.mk_out_eq_mul K (t i * (n.out : G))
  dsimp only
  rw [hq, hw i _ n.out.property k hk, f.isHeckeFunction.mul_right _ hk]

instance : Zero (K.HeckeFunctionAlgebra A) := ⟨⟨0, K.isHeckeFunction_zero⟩⟩

instance : Add (K.HeckeFunctionAlgebra A) :=
  ⟨fun f f' ↦ ⟨f + f', f.isHeckeFunction.add f'.isHeckeFunction⟩⟩

instance : SMul A (K.HeckeFunctionAlgebra A) := ⟨fun c f ↦ ⟨c • f, f.isHeckeFunction.smul c⟩⟩

instance : SMul ℕ (K.HeckeFunctionAlgebra A) :=
  ⟨fun n f ↦ ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isHeckeFunction.smul (n : A)⟩⟩

instance : One (K.HeckeFunctionAlgebra A) :=
  ⟨⟨Set.indicator (K : Set G) 1, K.isHeckeFunction_indicator_one⟩⟩

instance : Mul (K.HeckeFunctionAlgebra A) :=
  ⟨fun f f' ↦ ⟨K.heckeConv f f', f.isHeckeFunction.heckeConv f'.isHeckeFunction⟩⟩

/-- The zero Hecke function evaluates pointwise, as required by Mathlib's `FunLike` API. With
`IsAddApply`, this provides the `simp` lemmas `FunLike.coe_zero` and `FunLike.coe_add`. -/
instance : IsZeroApply (K.HeckeFunctionAlgebra A) where

/-- Addition of Hecke functions evaluates pointwise, as required by Mathlib's `FunLike` API. -/
instance : IsAddApply (K.HeckeFunctionAlgebra A) where

/-- Scalar multiplication of Hecke functions evaluates pointwise, as required by Mathlib's
`FunLike` API; this provides the `simp` lemma `FunLike.coe_smul`. -/
instance instIsSMulApply : IsSMulApply A (K.HeckeFunctionAlgebra A) where

/-- Natural multiples of Hecke functions evaluate pointwise, as required by Mathlib's `FunLike`
API. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (K.HeckeFunctionAlgebra A) where

@[simp] theorem coe_one : ⇑(1 : K.HeckeFunctionAlgebra A) = Set.indicator (K : Set G) 1 := (rfl)

@[simp] theorem coe_mul (f f' : K.HeckeFunctionAlgebra A) : ⇑(f * f') = K.heckeConv f f' := (rfl)

theorem mul_apply (f f' : K.HeckeFunctionAlgebra A) (x : G) :
    (f * f') x = ∑ᶠ q : G ⧸ K, f q.out * f' (q.out⁻¹ * x) := by
  rw [coe_mul, heckeConv_def]

/-- The sum of a product `f * f'` of Hecke functions over a translate `g H`, modulo `H ∩ K`, in
terms of the sums of `f'` over translates of `H`. -/
theorem finsum_mul_apply_mul_out (f f' : K.HeckeFunctionAlgebra A) (H : Subgroup G) (g : G) :
    ∑ᶠ u : H ⧸ K.subgroupOf H, (f * f') (g * u.out) =
      ∑ᶠ q : G ⧸ K, f q.out * ∑ᶠ u : H ⧸ K.subgroupOf H, f' (q.out⁻¹ * g * u.out) :=
  Subgroup.finsum_heckeConv_apply_mul_out f.isHeckeFunction.finite_support
    (fun x _ hk ↦ f'.isHeckeFunction.mul_right x hk) f'.isHeckeFunction.finite_support H g

instance : AddCommMonoid (K.HeckeFunctionAlgebra A) :=
  DFunLike.coe_injective.addCommMonoid _ FunLike.coe_zero FunLike.coe_add fun _ _ ↦
    FunLike.coe_smul _ _

instance : Module A (K.HeckeFunctionAlgebra A) where
  one_smul f := ext fun x ↦ by simp
  mul_smul c c' f := ext fun x ↦ by simp [mul_assoc]
  smul_zero c := ext fun x ↦ by simp
  smul_add c f f' := ext fun x ↦ by simp [mul_add]
  add_smul c c' f := ext fun x ↦ by simp [add_mul]
  zero_smul f := ext fun x ↦ by simp

instance : Semiring (K.HeckeFunctionAlgebra A) where
  mul_assoc f₁ f₂ f₃ := ext fun x ↦ by
    simp only [coe_mul, f₁.isHeckeFunction.heckeConv_assoc f₂.isHeckeFunction f₃.isHeckeFunction]
  one_mul f := ext fun x ↦ by
    rw [coe_mul, coe_one, heckeConv_indicator_one_left fun g _ hk ↦ f.isHeckeFunction.mul_left g hk]
  mul_one f := ext fun x ↦ by
    rw [coe_mul, coe_one,
      heckeConv_indicator_one_right fun g _ hk ↦ f.isHeckeFunction.mul_right g hk]
  zero_mul f := ext fun x ↦ by rw [coe_mul, FunLike.coe_zero, heckeConv_zero_left]
  mul_zero f := ext fun x ↦ by rw [coe_mul, FunLike.coe_zero, heckeConv_zero_right]
  left_distrib f f₁ f₂ := ext fun x ↦ by
    simp only [coe_mul, FunLike.coe_add, heckeConv_add_right K f.isHeckeFunction.finite_support]
  right_distrib f₁ f₂ f := ext fun x ↦ by
    simp only [coe_mul, FunLike.coe_add, heckeConv_add_left K f₁.isHeckeFunction.finite_support
      f₂.isHeckeFunction.finite_support]

open scoped Pointwise in
/-- The support of a Hecke product `f * f'` is contained in the pointwise product of the supports
of `f` and `f'`. -/
theorem support_mul_subset (f f' : K.HeckeFunctionAlgebra A) :
    Function.support (⇑(f * f') : G → A) ⊆
      Function.support (f : G → A) * Function.support (f' : G → A) := by
  intro x hx
  rw [Function.mem_support, mul_apply] at hx
  by_contra hnot
  refine hx ?_
  have hzero : ∀ q : G ⧸ K, f q.out * f' (q.out⁻¹ * x) = 0 := fun q ↦ by
    by_contra hq
    exact hnot (Set.mem_mul.mpr ⟨q.out, left_ne_zero_of_mul hq, q.out⁻¹ * x,
      right_ne_zero_of_mul hq, mul_inv_cancel_left _ _⟩)
  simp [hzero]

open scoped Pointwise in
/-- For `m ≠ 0`, the support of `f ^ m` in `K.HeckeFunctionAlgebra A` is contained in the `m`-fold
pointwise product of the support of `f`. -/
theorem support_pow_subset (f : K.HeckeFunctionAlgebra A) {m : ℕ} (hm : m ≠ 0) :
    Function.support (⇑(f ^ m) : G → A) ⊆ (Function.support (f : G → A)) ^ m := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' f, pow_succ' (Function.support (f : G → A))]
      exact (support_mul_subset f (f ^ (n + 1))).trans (Set.mul_subset_mul_left ih)

instance : Algebra A (K.HeckeFunctionAlgebra A) :=
  Algebra.ofModule
    (fun c f f' ↦ ext fun x ↦ by
      simp only [coe_mul, FunLike.coe_smul, heckeConv_smul_left K f.isHeckeFunction.finite_support])
    (fun c f f' ↦ ext fun x ↦ by
      simp only [coe_mul, FunLike.coe_smul,
        heckeConv_smul_right K f.isHeckeFunction.finite_support])

@[simp] theorem coe_algebraMap (c : A) :
    ⇑(algebraMap A (K.HeckeFunctionAlgebra A) c) = c • Set.indicator (K : Set G) 1 := by
  rw [Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, coe_one]

/-- On a `K`-fixed vector, the Hecke operator of a product of Hecke functions is the composite of
their Hecke operators. -/
theorem heckeOp_mul (f f' : K.HeckeFunctionAlgebra A) (π : Representation A G W) {v : W}
    (hv : ∀ k ∈ K, π k v = v) :
    π.heckeOp K ⇑(f * f') v = π.heckeOp K f (π.heckeOp K f' v) := by
  rw [coe_mul, f'.isHeckeFunction.heckeOp_comp f.isHeckeFunction hv]

end Subgroup.HeckeFunctionAlgebra

/-- **Hecke operators commute with intertwining maps.** An intertwining map carries the operator of
a Hecke function on its source to the operator of the same function on its target. -/
theorem Representation.IntertwiningMap.apply_heckeOp {K : Subgroup G} {W' : Type*}
    [AddCommMonoid W'] [Module A W'] {π : Representation A G W} {σ : Representation A G W'}
    (T : IntertwiningMap π σ) (f : K.HeckeFunctionAlgebra A) (v : W) :
    T (π.heckeOp K f v) = σ.heckeOp K f (T v) := by
  have hf := f.isHeckeFunction.finite_support
  rw [← π.heckeOperator_apply_eq_heckeOp hf, ← σ.heckeOperator_apply_eq_heckeOp hf]
  exact heckeOperator_apply_map hf T.toLinearMap (fun g _ ↦ T.isIntertwining π σ g) v

/-! ### The action on `K`-fixed vectors -/

namespace Representation

variable (π : Representation A G W) (K : Subgroup G)

/-- The action of the algebra of Hecke functions on the `K`-fixed vectors of a representation `π`
of `G`: the `A`-algebra homomorphism sending a Hecke function `f` to the Hecke operator
`v ↦ ∑ᶠ q : G ⧸ K, f q.out • π q.out v`. -/
def heckeAction : K.HeckeFunctionAlgebra A →ₐ[A] Module.End A ↥(weightSpace (π.comp K.subtype) 1) :=
  AlgHom.ofLinearMap
    { toFun f :=
        { toFun v := ⟨π.heckeOp K f v, mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun _ hk ↦
            π.heckeOp_mem_fixed f.isHeckeFunction
              (mem_weightSpace_comp_subgroup_subtype_one_iff.1 v.property) hk⟩
          map_add' v v' := Subtype.ext (π.heckeOp_add_right f.isHeckeFunction.finite_support v v')
          map_smul' c v :=
            Subtype.ext (π.heckeOp_smul_right f.isHeckeFunction.finite_support c v) }
      map_add' f f' := LinearMap.ext fun v ↦ Subtype.ext
        (π.heckeOp_add_left f.isHeckeFunction.finite_support f'.isHeckeFunction.finite_support v)
      map_smul' c f := LinearMap.ext fun v ↦ Subtype.ext
        (π.heckeOp_smul_left f.isHeckeFunction.finite_support c v) }
    (LinearMap.ext fun v ↦ Subtype.ext
      (π.heckeOp_indicator_one (mem_weightSpace_comp_subgroup_subtype_one_iff.1 v.property)))
    fun f f' ↦ LinearMap.ext fun v ↦ Subtype.ext
      (f.heckeOp_mul f' π (mem_weightSpace_comp_subgroup_subtype_one_iff.1 v.property))

@[simp] theorem coe_heckeAction_apply (f : K.HeckeFunctionAlgebra A)
    (v : ↥(weightSpace (π.comp K.subtype) 1)) :
    (π.heckeAction K f v : W) = π.heckeOp K f v :=
  (rfl)

end Representation

/-! ### Commutativity -/

namespace Subgroup.HeckeFunctionAlgebra

variable {K : Subgroup G}

/-- If two Hecke functions commute in `Subgroup.HeckeFunctionAlgebra K A`, their Hecke operators
commute on the `K`-fixed vectors of every representation of `G`. -/
theorem heckeOp_comm_of_commute {f f' : K.HeckeFunctionAlgebra A} (h : Commute f f')
    (π : Representation A G W) {v : W} (hv : ∀ k ∈ K, π k v = v) :
    π.heckeOp K f (π.heckeOp K f' v) = π.heckeOp K f' (π.heckeOp K f v) := by
  rw [← heckeOp_mul f f' π hv, ← heckeOp_mul f' f π hv, h.eq]

open Representation in
/-- Two Hecke functions commute if and only if their Hecke operators commute on the basis vector of
the coset `K` in `A[G ⧸ K]`, under the representation of `G` by left translations. -/
theorem commute_iff_heckeOp_ofMulAction_comm {f f' : K.HeckeFunctionAlgebra A} :
    Commute f f' ↔
      (ofMulAction A G (G ⧸ K)).heckeOp K f
          ((ofMulAction A G (G ⧸ K)).heckeOp K f' (single ((1 : G) : G ⧸ K) 1)) =
        (ofMulAction A G (G ⧸ K)).heckeOp K f'
          ((ofMulAction A G (G ⧸ K)).heckeOp K f (single ((1 : G) : G ⧸ K) 1)) := by
  have hv (k : G) (hk : k ∈ K) := mem_stabilizer.1 (le_stabilizer_ofMulAction_single_one A K hk)
  refine ⟨fun h ↦ heckeOp_comm_of_commute h _ hv, fun h ↦ DFunLike.coe_injective ?_⟩
  rw [← heckeOp_mul f f' _ hv, ← heckeOp_mul f' f _ hv] at h
  exact eq_of_heckeOp_ofMulAction_single_mk_one_eq
    (f * f').isHeckeFunction.finite_support (fun g _ hk ↦ (f * f').isHeckeFunction.mul_right g hk)
    (f' * f).isHeckeFunction.finite_support (fun g _ hk ↦ (f' * f).isHeckeFunction.mul_right g hk) h

/-- Two Hecke functions commute if and only if their Hecke operators commute on the `K`-fixed
vectors of every representation of `G` on an `A`-module in the universe `max u v`, where
`G : Type u` and `A : Type v`. -/
theorem commute_iff_forall_heckeOp_comm {f f' : K.HeckeFunctionAlgebra A} :
    Commute f f' ↔ ∀ (W : Type max u v) [AddCommMonoid W] [Module A W]
      (π : Representation A G W) (v : W), (∀ k ∈ K, π k v = v) →
        π.heckeOp K f (π.heckeOp K f' v) = π.heckeOp K f' (π.heckeOp K f v) :=
  ⟨fun h _ _ _ π _ hv ↦ heckeOp_comm_of_commute h π hv, fun h ↦
    commute_iff_heckeOp_ofMulAction_comm.2 (h _ _ _ fun _ hk ↦
      Representation.mem_stabilizer.1 (Representation.le_stabilizer_ofMulAction_single_one A K hk))⟩

/-- **Gelfand's trick.** If an automorphism `τ` of `G` sends every `g⁻¹` into `K * g * K`, any two
Hecke functions commute. -/
theorem commute_of_inv_mem_doubleCoset (τ : G ≃* G)
    (hτg : ∀ g : G, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) (f f' : K.HeckeFunctionAlgebra A) :
    Commute f f' :=
  DFunLike.coe_injective <| by
    rw [coe_mul, coe_mul, f.isHeckeFunction.heckeConv_comm f'.isHeckeFunction τ hτg]

end Subgroup.HeckeFunctionAlgebra

end
