/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.RingTheory.Almost.ProZero
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Uniformly almost-pro-zero module towers

`IsUniformlyAlmostProZero` measures uniform annihilation of tower transitions in a
basic setup and is preserved by subtowers and quotient towers with the same scalars and constants.
If `F` is uniformly almost-pro-zero for `g` in `S`, the elements `t k` lie in
`S.ideal`, and the products `g k * t k` form a compatible root system, then `F` is
almost-pro-zero for the root setup of those products.

A morphism `f : L ⟶ F` from a constant tower of modules is a *uniform almost-pro-isomorphism*
(`IsUniformAlmostProIso`) if each component `L → F_n` has almost zero kernel and the cokernel
tower is uniformly almost-pro-zero. Bhatt's quantitative Riemann extension theorem asserts that the
map from `A ⧸ tᵐ` to the tower of bounded functions on the rational annuli `{|tⁿ| ≤ |g|}`, modulo
`tᵐ`, is one, with constants `c k = pᵏ m`. Such a morphism is an almost-pro-isomorphism for the
root setup of the products `g k * t k`
(`IsUniformAlmostProIso.almostProIsomorphisms_ofCompatibleRoots`).

See Bhatt, *On the direct summand conjecture and its derived variant*, Theorem 4.2(2)
and Remark 4.3.
-/

public section

namespace TauCeti.Almost.BasicSetup

open CategoryTheory Limits Opposite ZeroObject

universe v u

variable {V : Type u} [CommRing V]

/-- A module tower `F` is uniformly almost-pro-zero for scalars `g` in the basic setup `S`
with constants `c` if, at each precision `k` and every level `n`, the image of the
transition from `n + c k` to `n` is killed by `g k * ε` for every `ε ∈ S.ideal`.
No compatibility of `g` is needed to state the condition. -/
def IsUniformlyAlmostProZero (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) : Prop :=
  ∀ k n, ∀ ε ∈ S.ideal, ∀ x, (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0

/-- Uniform almost-pro-zero is the corresponding pointwise annihilation condition on transitions.

This is not a simp lemma: expanding into nested quantifiers would hide the predicate from
specialized simp lemmas, such as the zero-tower rule. -/
theorem isUniformlyAlmostProZero_iff (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, ∀ x,
        (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0 :=
  Iff.rfl

/-- Uniform almost-pro-zero holds iff each specified tower map is annihilated as a morphism
by every product `g k * ε` with `ε ∈ S.ideal`. -/
theorem isUniformlyAlmostProZero_iff_map (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, (g k * ε) • F.map (homOfLE (Nat.le_add_right n (c k))).op = 0 := by
  simp only [isUniformlyAlmostProZero_iff, ModuleCat.hom_ext_iff, ModuleCat.hom_smul,
    ModuleCat.hom_zero, LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.zero_apply,
    ModuleTower.transitionOfLE_def]

/-- The zero module tower is uniformly almost-pro-zero for any scalars `g` and constants `c`. -/
@[simp]
theorem isUniformlyAlmostProZero_zero (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ) :
    S.IsUniformlyAlmostProZero g c (0 : ModuleTower.{v} V) := by
  intro k n ε _ x
  simp [ModuleTower.transitionOfLE_def]

/-- Uniform almost-pro-zero for `T` implies it for a setup `S` with smaller ideal. -/
theorem IsUniformlyAlmostProZero.mono {S T : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F : ModuleTower.{v} V} (hF : T.IsUniformlyAlmostProZero g c F) (hST : S.ideal ≤ T.ideal) :
    S.IsUniformlyAlmostProZero g c F := by
  intro k n ε hε x
  exact hF k n ε (hST hε) x

/-- A subtower given by a monomorphism into a uniformly almost-pro-zero tower is uniformly
almost-pro-zero for the same scalars and constants. -/
theorem IsUniformlyAlmostProZero.of_mono {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F G : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (f : G ⟶ F) [Mono f] :
    S.IsUniformlyAlmostProZero g c G := by
  apply (isUniformlyAlmostProZero_iff_map S g c G).mpr
  intro k n ε hε
  apply zero_of_comp_mono (f.app (Opposite.op n))
  rw [Linear.smul_comp, f.naturality, ← Linear.comp_smul,
    (isUniformlyAlmostProZero_iff_map S g c F).mp hF k n ε hε, comp_zero]

/-- A quotient tower given by an epimorphism from a uniformly almost-pro-zero tower is uniformly
almost-pro-zero for the same scalars and constants. -/
theorem IsUniformlyAlmostProZero.of_epi {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F G : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (f : F ⟶ G) [Epi f] :
    S.IsUniformlyAlmostProZero g c G := by
  apply (isUniformlyAlmostProZero_iff_map S g c G).mpr
  intro k n ε hε
  apply zero_of_epi_comp (f.app (Opposite.op (n + c k)))
  rw [Linear.comp_smul, ← f.naturality, ← Linear.smul_comp,
    (isUniformlyAlmostProZero_iff_map S g c F).mp hF k n ε hε, zero_comp]

/-- For a uniformly almost-pro-zero tower for `g` in `S`, compatible products
`g k * t k` give an almost-pro-zero bound if every `t k` is in `S.ideal`.
In the root setup of `t`, the latter holds by `root_mem_ofCompatibleRoots_ideal`. -/
theorem ofCompatibleRoots_isAlmostProZero_of_isUniformlyAlmostProZero
    {S : BasicSetup V} {p : ℕ} (hp : 2 ≤ p)
    {g t : ℕ → V} (hgt : ∀ k, (g (k + 1) * t (k + 1)) ^ p = g k * t k)
    (ht : ∀ k, t k ∈ S.ideal) {c : ℕ → ℕ} {F : ModuleTower.{v} V}
    (hF : S.IsUniformlyAlmostProZero g c F) :
    (ofCompatibleRoots (ϖ := fun k ↦ g k * t k) hp hgt).IsAlmostProZero F := by
  refine (ofCompatibleRoots_isAlmostProZero_iff_transitionOfLE
    (ϖ := fun k ↦ g k * t k) hp hgt F).mpr fun k n ↦ ?_
  exact ⟨n + c k, Nat.le_add_right n (c k), hF k n (t k) (ht k)⟩

/-- The constants `c` of a uniformly almost-pro-zero tower can be increased pointwise. -/
theorem IsUniformlyAlmostProZero.of_le_constants {S : BasicSetup V} {g : ℕ → V} {c d : ℕ → ℕ}
    {F : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (hcd : c ≤ d) :
    S.IsUniformlyAlmostProZero g d F := by
  intro k n ε hε x
  have hnd : n + c k ≤ n + d k := Nat.add_le_add_left (hcd k) n
  have hx : (g k * ε) •
      F.transitionOfLE (Nat.le_add_right n (c k)) (F.transitionOfLE hnd x) = 0 :=
    hF k n ε hε (F.transitionOfLE hnd x)
  simpa only [F.transitionOfLE_transitionOfLE] using hx

/-- In a uniformly almost-pro-zero tower for `g` in `S`, every `g k * ε` with `ε ∈ S.ideal` kills
the tower as a pro-object. -/
theorem IsUniformlyAlmostProZero.isProTorsionBy {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (k : ℕ) {ε : V}
    (hε : ε ∈ S.ideal) : F.IsProTorsionBy (g k * ε) :=
  (F.isProTorsionBy_iff_forall_exists_le _).mpr fun n ↦
    ⟨n + c k, Nat.le_add_right n (c k), (isUniformlyAlmostProZero_iff_map S g c F).mp hF k n ε hε⟩

/-- A tower of almost zero modules is uniformly almost-pro-zero, for any scalars and constants. -/
theorem isUniformlyAlmostProZero_of_forall_isAlmostZero {S : BasicSetup V} {g : ℕ → V}
    {c : ℕ → ℕ} {F : ModuleTower.{v} V} (hF : ∀ n, S.IsAlmostZero (F.obj n)) :
    S.IsUniformlyAlmostProZero g c F := fun _ _ _ hε _ ↦ by
  rw [mul_smul, (hF _).smul_eq_zero hε, smul_zero]

/-- For the root setup of a compatible system of `p`-power roots `t`, a tower of modules is
uniformly almost-pro-zero iff for all `k`, `n` and `l` the image of the transition
`F_{n + c k} → F_n` is killed by `g k * t l` (Bhatt, Theorem 4.2(2)). -/
theorem ofCompatibleRoots_isUniformlyAlmostProZero_iff {p : ℕ} (hp : 2 ≤ p) {t : ℕ → V}
    (ht : ∀ n, t (n + 1) ^ p = t n) (g : ℕ → V) (c : ℕ → ℕ) (F : ModuleTower.{v} V) :
    (ofCompatibleRoots hp ht).IsUniformlyAlmostProZero g c F ↔
      ∀ k n l x, (g k * t l) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0 := by
  refine ⟨fun hF k n l ↦ hF k n _ (root_mem_ofCompatibleRoots_ideal hp ht l),
    fun hF k n ε hε x ↦ ?_⟩
  obtain ⟨l, d, rfl⟩ := (mem_ofCompatibleRoots_ideal hp ht).mp hε
  rw [← mul_assoc, mul_comm (g k * t l) d, mul_smul, hF, smul_zero]

/-- **The cokernel tower.** For a morphism of module towers `f : G ⟶ F`, the cokernel tower
is uniformly almost-pro-zero iff for all `k` and `n`, every `ε ∈ S.ideal` and every
`x ∈ F_{n + c k}`, the element `(g k * ε) • ρ(x)` lies in the image of `G_n → F_n`, where
`ρ : F_{n + c k} → F_n` is the transition. -/
theorem isUniformlyAlmostProZero_cokernel_iff {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {G F : ModuleTower.{v} V} (f : G ⟶ F) :
    S.IsUniformlyAlmostProZero g c (cokernel f) ↔
      ∀ k n, ∀ ε ∈ S.ideal, ∀ x, (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x ∈
        LinearMap.range (f.app (op n)).hom := by
  -- Evaluating the cokernel sequence `G ⟶ F ⟶ cokernel f` at `n` gives an exact sequence of
  -- modules with surjective second map.
  have hexact (n : ℕ) : Function.Exact (f.app (op n)).hom ((cokernel.π f).app (op n)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((ShortComplex.exact_cokernel f).map_of_epi_of_preservesCokernel
        ((evaluation ℕᵒᵖ (ModuleCat.{v} V)).obj (op n)) inferInstance inferInstance)
  have hsurj (n : ℕ) : Function.Surjective ((cokernel.π f).app (op n)).hom :=
    (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance (op n))
  rw [isUniformlyAlmostProZero_iff]
  refine forall₄_congr fun k n ε _ ↦ (hsurj _).forall.trans (forall_congr' fun x ↦ ?_)
  rw [← LinearMap.comp_apply, ← ModuleTower.app_comp_transitionOfLE, LinearMap.comp_apply,
    ← map_smul, hexact n, LinearMap.mem_range, Set.mem_range]

/-- A morphism `f : L ⟶ F` from a constant tower of modules to a module tower `F` is a *uniform
almost-pro-isomorphism* for scalars `g` in the basic setup `S` with constants `c` if every
component `L → F_n` has almost zero kernel and the cokernel tower is uniformly almost-pro-zero
for `g` in `S` with constants `c` (Bhatt, Theorem 4.2). -/
def IsUniformAlmostProIso (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ) {L : ModuleCat.{v} V}
    {F : ModuleTower.{v} V} (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) : Prop :=
  (∀ n, S.IsAlmostZero (LinearMap.ker (f.app (op n)).hom)) ∧
    S.IsUniformlyAlmostProZero g c (cokernel f)

section UniformAlmostProIso

variable {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ} {L : ModuleCat.{v} V} {F : ModuleTower.{v} V}

/-- A morphism from a constant tower is a uniform almost-pro-isomorphism iff its kernels are
almost zero and its cokernel tower is uniformly almost-pro-zero. -/
theorem isUniformAlmostProIso_iff (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) :
    S.IsUniformAlmostProIso g c f ↔
      (∀ n, S.IsAlmostZero (LinearMap.ker (f.app (op n)).hom)) ∧
        S.IsUniformlyAlmostProZero g c (cokernel f) :=
  Iff.rfl

/-- **Elementwise form.** A morphism `f : L ⟶ F` from a constant tower is a uniform
almost-pro-isomorphism iff every `ε ∈ S.ideal` kills every `a ∈ L` with `f_n a = 0`, and for all
`k` and `n`, every `ε ∈ S.ideal` and every `x ∈ F_{n + c k}`, the element `(g k * ε) • ρ(x)` lies
in the image of `f_n`, where `ρ : F_{n + c k} → F_n` is the transition. -/
theorem isUniformAlmostProIso_iff_forall (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) :
    S.IsUniformAlmostProIso g c f ↔
      (∀ n, ∀ ε ∈ S.ideal, ∀ a, (f.app (op n)).hom a = 0 → ε • a = 0) ∧
        ∀ k n, ∀ ε ∈ S.ideal, ∀ x,
          (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x ∈
            LinearMap.range (f.app (op n)).hom := by
  rw [isUniformAlmostProIso_iff, isUniformlyAlmostProZero_cokernel_iff]
  refine and_congr (forall_congr' fun n ↦ isAlmostZero_iff.trans ?_) Iff.rfl
  simp only [Subtype.forall, LinearMap.mem_ker, Submodule.mk_eq_zero, SetLike.mk_smul_mk]

/-- The constants of a uniform almost-pro-isomorphism can be increased pointwise. -/
theorem IsUniformAlmostProIso.of_le_constants {f : (Functor.const ℕᵒᵖ).obj L ⟶ F}
    (hf : S.IsUniformAlmostProIso g c f) {d : ℕ → ℕ} (hcd : c ≤ d) :
    S.IsUniformAlmostProIso g d f :=
  ⟨hf.1, hf.2.of_le_constants hcd⟩

/-- **Uniform almost-pro-isomorphisms are almost-pro-isomorphisms.** If every `t k` lies in
`S.ideal` and the products `g k * t k` form a compatible system of `p`-power roots, then a uniform
almost-pro-isomorphism for `g` in `S` from a constant tower is an almost-pro-isomorphism for the
root setup of those products (Bhatt, Theorem 4.2(3)). -/
theorem IsUniformAlmostProIso.almostProIsomorphisms_ofCompatibleRoots {p : ℕ} (hp : 2 ≤ p)
    {t : ℕ → V} (hgt : ∀ k, (g (k + 1) * t (k + 1)) ^ p = g k * t k)
    (ht : ∀ k, t k ∈ S.ideal) {f : (Functor.const ℕᵒᵖ).obj L ⟶ F}
    (hf : S.IsUniformAlmostProIso g c f) :
    (ofCompatibleRoots (ϖ := fun k ↦ g k * t k) hp hgt).almostProIsomorphisms ℕᵒᵖ
      (ModuleCat.{v} V) f := by
  -- The root setup of the products `g k * t k` has a smaller ideal than `S`.
  have hle : (ofCompatibleRoots (ϖ := fun k ↦ g k * t k) hp hgt).ideal ≤ S.ideal := by
    rw [ofCompatibleRoots_ideal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact S.ideal.mul_mem_left _ (ht k)
  refine ⟨isAlmostProZero_of_forall_isAlmostZero fun j ↦ ?_,
    ofCompatibleRoots_isAlmostProZero_of_isUniformlyAlmostProZero hp hgt ht hf.2⟩
  -- Each term of the kernel tower embeds into the kernel of the corresponding component of `f`.
  have hinj : Function.Injective ((kernel.ι f).app j).hom :=
    (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance j)
  have hker (x : (kernel f).obj j) : (f.app j).hom (((kernel.ι f).app j).hom x) = 0 := by
    rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, kernel.condition]; rfl
  have hS : S.IsAlmostZero ((kernel f).obj j) :=
    (hf.1 j.unop).of_injective (f := LinearMap.codRestrict _ _ hker) fun x y hxy ↦
      hinj (congrArg Subtype.val hxy)
  exact isAlmostZero_iff_le_annihilator.mpr (hle.trans (isAlmostZero_iff_le_annihilator.mp hS))

end UniformAlmostProIso

end TauCeti.Almost.BasicSetup
