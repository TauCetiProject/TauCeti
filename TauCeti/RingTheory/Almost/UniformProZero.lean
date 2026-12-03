/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.ProZero
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Uniformly almost-pro-zero towers

Let `S = (V, m)` be a basic setup, `g = (g k)ₖ` a sequence of elements of `V` and `c : ℕ → ℕ` a
sequence of constants. A tower `N₀ ← N₁ ← ⋯` in a `V`-linear category is *uniformly
almost-pro-zero* with respect to `g`, in `S`-almost mathematics, with constants `c`, if for all `k`
and `n` every `g k * ε` with `ε ∈ m` kills the transition `N_{n + c k} → N_n`. For the root setup of
a compatible system of `p`-power roots `t l = t^{1/p^l}` and the roots `g k = g^{1/p^k}` of a second
element, this says that the image of `N_{n + c k} → N_n` is killed by every `g^{1/p^k} t^{1/p^l}`
(Bhatt, Theorem 4.2(2) and Remark 4.3). The point is that the step `c k` does not depend on `n`;
this is what lets the condition survive derived tensor products, unlike the weaker condition of
being almost-pro-zero (`TauCeti.Almost.BasicSetup.IsAlmostProZero`), in which the step may depend
on `n` too.

A morphism `f : L → N` from a constant tower of modules is a *uniform almost-pro-isomorphism* if
each component `L → N_n` has almost zero kernel and the cokernel tower is uniformly
almost-pro-zero. Bhatt's quantitative Riemann extension theorem asserts that the map from
`A ⧸ tᵐ` to the tower of bounded functions on the rational annuli `{|tⁿ| ≤ |g|}`, modulo `tᵐ`, is
one, with constants `c k = pᵏ m`. Such a morphism is an almost-pro-isomorphism for the root
setup of the products `t l * g l`, the roots of `t g`.

## Main declarations

* `TauCeti.Almost.BasicSetup.IsUniformlyAlmostProZero`: uniformly almost-pro-zero towers, with
  the elementwise form `TauCeti.Almost.BasicSetup.isUniformlyAlmostProZero_iff_transitionOfLE`
  for towers of modules and the form
  `TauCeti.Almost.BasicSetup.ofCompatibleRoots_isUniformlyAlmostProZero_iff` testing only the
  roots of a root setup.
* `TauCeti.Almost.BasicSetup.IsUniformlyAlmostProZero.isAlmostProZero`: a uniformly
  almost-pro-zero tower is almost-pro-zero for the root setup of `t g`.
* `TauCeti.Almost.BasicSetup.IsUniformlyAlmostProZero.mono`: the constants may be increased.
* `TauCeti.Almost.BasicSetup.IsUniformlyAlmostProZero.of_mono` and
  `TauCeti.Almost.BasicSetup.IsUniformlyAlmostProZero.of_epi`: subtowers and quotient towers.
* `TauCeti.Almost.BasicSetup.isUniformlyAlmostProZero_cokernel_iff`: the cokernel tower of a
  morphism of towers of modules is uniformly almost-pro-zero iff the multiples
  `g k * ε • ρ(x)` of the transitions lie in the image of the morphism.
* `TauCeti.Almost.BasicSetup.IsUniformAlmostProIso`: uniform almost-pro-isomorphisms from a
  constant tower, with the elementwise form
  `TauCeti.Almost.BasicSetup.isUniformAlmostProIso_iff_forall`, and
  `TauCeti.Almost.BasicSetup.IsUniformAlmostProIso.almostProIsomorphisms`: they are
  almost-pro-isomorphisms for the root setup of `t g`.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  Theorem 4.2 and Remark 4.3.
-/

public section

namespace TauCeti.Almost.BasicSetup

open CategoryTheory Limits Opposite

universe v u u₂ v₂

variable {V : Type u} [CommRing V] (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)

section Preadditive

variable {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear V C]

/-- A tower `F : ℕᵒᵖ ⥤ C` in a `V`-linear category is *uniformly almost-pro-zero* with respect to
the sequence `g`, in almost mathematics for the basic setup `S`, with constants `c`, if for all `k`
and `n` and every `ε ∈ m` the scalar `g k * ε` kills the transition `F (n + c k) ⟶ F n`. For a
tower of modules and the root setup of `t^{1/p^∞}`, with `g k = g^{1/p^k}`, this is Bhatt's
condition that the image of `N_{n + c k} → N_n` is killed by every `g^{1/p^k} t^{1/p^l}`
(`ofCompatibleRoots_isUniformlyAlmostProZero_iff_transitionOfLE`). -/
def IsUniformlyAlmostProZero (F : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ k n, ∀ ε ∈ S.ideal, (g k * ε) • F.map (homOfLE (Nat.le_add_right n (c k))).op = 0

variable {S g c}

theorem isUniformlyAlmostProZero_iff (F : ℕᵒᵖ ⥤ C) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, (g k * ε) • F.map (homOfLE (Nat.le_add_right n (c k))).op = 0 :=
  Iff.rfl

/-- The constants of a uniformly almost-pro-zero tower may be increased: the transition
`F (n + c' k) ⟶ F n` factors through `F (n + c k) ⟶ F n`. -/
theorem IsUniformlyAlmostProZero.mono {F : ℕᵒᵖ ⥤ C} (hF : S.IsUniformlyAlmostProZero g c F)
    {c' : ℕ → ℕ} (hc : c ≤ c') : S.IsUniformlyAlmostProZero g c' F := fun k n ε hε ↦ by
  have hle : n + c k ≤ n + c' k := Nat.add_le_add_left (hc k) n
  rw [Subsingleton.elim (homOfLE (Nat.le_add_right n (c' k))).op
      ((homOfLE hle).op ≫ (homOfLE (Nat.le_add_right n (c k))).op),
    F.map_comp, ← Linear.comp_smul, hF k n ε hε, comp_zero]

/-- In a uniformly almost-pro-zero tower, every `g k * ε` with `ε ∈ m` kills the tower as a
pro-object. -/
theorem IsUniformlyAlmostProZero.isProTorsionBy {F : ℕᵒᵖ ⥤ C}
    (hF : S.IsUniformlyAlmostProZero g c F) (k : ℕ) {ε : V} (hε : ε ∈ S.ideal) :
    F.IsProTorsionBy (g k * ε) :=
  (F.isProTorsionBy_iff_forall_exists_le _).mpr fun n ↦
    ⟨n + c k, Nat.le_add_right n (c k), hF k n ε hε⟩

/-- A subtower of a uniformly almost-pro-zero tower is uniformly almost-pro-zero with the same
constants. It suffices that `f` is a monomorphism in each component. -/
theorem IsUniformlyAlmostProZero.of_mono {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G) [∀ j, Mono (f.app j)]
    (hG : S.IsUniformlyAlmostProZero g c G) : S.IsUniformlyAlmostProZero g c F :=
  fun k n ε hε ↦ zero_of_comp_mono (f.app (op n)) <| by
    rw [Linear.smul_comp, f.naturality, ← Linear.comp_smul, hG k n ε hε, comp_zero]

/-- A quotient tower of a uniformly almost-pro-zero tower is uniformly almost-pro-zero with the
same constants. It suffices that `f` is an epimorphism in each component. -/
theorem IsUniformlyAlmostProZero.of_epi {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G) [∀ j, Epi (f.app j)]
    (hF : S.IsUniformlyAlmostProZero g c F) : S.IsUniformlyAlmostProZero g c G :=
  fun k n ε hε ↦ zero_of_epi_comp (f.app (op (n + c k))) <| by
    rw [Linear.comp_smul, ← f.naturality, ← Linear.smul_comp, hF k n ε hε, zero_comp]

section RootSetup

variable {p : ℕ} (hp : 2 ≤ p) {t : ℕ → V}

/-- For the root setup of a compatible system of `p`-power roots `t`, a tower is uniformly
almost-pro-zero iff every `g k * t l` kills the transition `F (n + c k) ⟶ F n`. -/
theorem ofCompatibleRoots_isUniformlyAlmostProZero_iff (ht : ∀ n, t (n + 1) ^ p = t n)
    (F : ℕᵒᵖ ⥤ C) :
    (ofCompatibleRoots hp ht).IsUniformlyAlmostProZero g c F ↔
      ∀ k n l, (g k * t l) • F.map (homOfLE (Nat.le_add_right n (c k))).op = 0 := by
  refine ⟨fun hF k n l ↦ hF k n _ (root_mem_ofCompatibleRoots_ideal hp ht l),
    fun hF k n ε hε ↦ ?_⟩
  obtain ⟨l, d, rfl⟩ := (mem_ofCompatibleRoots_ideal hp ht).mp hε
  rw [← mul_assoc, mul_comm, mul_smul, hF, smul_zero]

/-- **Uniformly almost-pro-zero towers are almost-pro-zero.** If every `t l` lies in `m` and the
products `t l * g l` form a compatible system of `p`-power roots, the roots of `t g`, then a tower
which is uniformly almost-pro-zero with respect to `g` is almost-pro-zero for the root setup of
`t g`: the image of `F (n + c k) ⟶ F n` is killed by `t k * g k`. -/
theorem IsUniformlyAlmostProZero.isAlmostProZero
    (htg : ∀ n, (t (n + 1) * g (n + 1)) ^ p = t n * g n) (ht : ∀ l, t l ∈ S.ideal)
    {F : ℕᵒᵖ ⥤ C} (hF : S.IsUniformlyAlmostProZero g c F) :
    (ofCompatibleRoots (ϖ := fun n ↦ t n * g n) hp htg).IsAlmostProZero F :=
  (ofCompatibleRoots_isAlmostProZero_iff hp htg F).mpr fun k j ↦
    ⟨op (j.unop + c k), (homOfLE (Nat.le_add_right j.unop (c k))).op, by
      rw [mul_comm]
      exact hF k j.unop _ (ht k)⟩

end RootSetup

end Preadditive

section ModuleTower

variable {S g c}

/-- A tower of almost zero modules is uniformly almost-pro-zero, with arbitrary constants. -/
theorem isUniformlyAlmostProZero_of_forall_isAlmostZero {F : ℕᵒᵖ ⥤ ModuleCat.{v} V}
    (hF : ∀ n, S.IsAlmostZero (F.obj n)) : S.IsUniformlyAlmostProZero g c F :=
  fun _ _ _ hε ↦ by ext x; simp [mul_smul, (hF _).smul_eq_zero hε]

/-- **Bhatt's condition.** A tower of modules is uniformly almost-pro-zero iff for all `k` and
`n` and every `ε ∈ m`, the scalar `g k * ε` kills the image of the transition
`N_{n + c k} → N_n`. -/
theorem isUniformlyAlmostProZero_iff_transitionOfLE (F : ModuleTower.{v} V) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, ∀ x,
        (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0 := by
  simp only [isUniformlyAlmostProZero_iff, ModuleCat.hom_ext_iff, ModuleCat.hom_smul,
    ModuleCat.hom_zero, LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.zero_apply,
    ModuleTower.transitionOfLE_def]

/-- For the root setup of a compatible system of `p`-power roots `t`, a tower of modules is
uniformly almost-pro-zero iff for all `k`, `n` and `l` the image of the transition
`N_{n + c k} → N_n` is killed by `g k * t l` (Bhatt, Theorem 4.2(2)). -/
theorem ofCompatibleRoots_isUniformlyAlmostProZero_iff_transitionOfLE {p : ℕ} (hp : 2 ≤ p)
    {t : ℕ → V} (ht : ∀ n, t (n + 1) ^ p = t n) (F : ModuleTower.{v} V) :
    (ofCompatibleRoots hp ht).IsUniformlyAlmostProZero g c F ↔
      ∀ k n l x, (g k * t l) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0 := by
  simp only [ofCompatibleRoots_isUniformlyAlmostProZero_iff, ModuleCat.hom_ext_iff,
    ModuleCat.hom_smul, ModuleCat.hom_zero, LinearMap.ext_iff, LinearMap.smul_apply,
    LinearMap.zero_apply, ModuleTower.transitionOfLE_def]

/-- **The cokernel tower.** For a morphism of towers of modules `f : G ⟶ F`, the cokernel tower
is uniformly almost-pro-zero iff for all `k` and `n`, every `ε ∈ m` and every `x ∈ F_{n + c k}`,
the element `(g k * ε) • ρ(x)` lies in the image of `G_n → F_n`, where `ρ : F_{n + c k} → F_n` is
the transition. -/
theorem isUniformlyAlmostProZero_cokernel_iff {G F : ModuleTower.{v} V} (f : G ⟶ F) :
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
  rw [isUniformlyAlmostProZero_iff_transitionOfLE]
  refine forall₄_congr fun k n ε _ ↦ (hsurj _).forall.trans (forall_congr' fun x ↦ ?_)
  rw [← LinearMap.comp_apply, ← ModuleTower.app_comp_transitionOfLE, LinearMap.comp_apply,
    ← map_smul, hexact n, LinearMap.mem_range, Set.mem_range]

end ModuleTower

section UniformAlmostProIso

/-- A morphism `f : L ⟶ F` from a constant tower of modules to a tower `F` is a *uniform
almost-pro-isomorphism* with respect to `g`, in almost mathematics for `S`, with constants `c`, if
every component `L → F_n` has almost zero kernel and the cokernel tower is uniformly
almost-pro-zero with constants `c` (Bhatt, Theorem 4.2). -/
def IsUniformAlmostProIso {L : ModuleCat.{v} V} {F : ModuleTower.{v} V}
    (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) : Prop :=
  (∀ n, S.IsAlmostZero (LinearMap.ker (f.app (op n)).hom)) ∧
    S.IsUniformlyAlmostProZero g c (cokernel f)

variable {S g c} {L : ModuleCat.{v} V} {F : ModuleTower.{v} V}

/-- A morphism from a constant tower is a uniform almost-pro-isomorphism iff its kernels are
almost zero and its cokernel tower is uniformly almost-pro-zero. -/
theorem isUniformAlmostProIso_iff (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) :
    S.IsUniformAlmostProIso g c f ↔
      (∀ n, S.IsAlmostZero (LinearMap.ker (f.app (op n)).hom)) ∧
        S.IsUniformlyAlmostProZero g c (cokernel f) :=
  Iff.rfl

/-- **Elementwise form.** A morphism `f : L ⟶ F` from a constant tower is a uniform
almost-pro-isomorphism iff every `ε ∈ m` kills every `a ∈ L` with `f_n a = 0`, and for all `k`
and `n`, every `ε ∈ m` and every `x ∈ F_{n + c k}`, the element `(g k * ε) • ρ(x)` lies in the
image of `f_n`, where `ρ : F_{n + c k} → F_n` is the transition. -/
theorem isUniformAlmostProIso_iff_forall (f : (Functor.const ℕᵒᵖ).obj L ⟶ F) :
    S.IsUniformAlmostProIso g c f ↔
      (∀ n, ∀ ε ∈ S.ideal, ∀ a, (f.app (op n)).hom a = 0 → ε • a = 0) ∧
        ∀ k n, ∀ ε ∈ S.ideal, ∀ x,
          (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x ∈
            LinearMap.range (f.app (op n)).hom := by
  rw [isUniformAlmostProIso_iff, isUniformlyAlmostProZero_cokernel_iff]
  refine and_congr (forall_congr' fun n ↦ isAlmostZero_iff.trans ?_) Iff.rfl
  simp only [Subtype.forall, LinearMap.mem_ker, Submodule.mk_eq_zero, SetLike.mk_smul_mk]

/-- The constants of a uniform almost-pro-isomorphism may be increased. -/
theorem IsUniformAlmostProIso.mono {f : (Functor.const ℕᵒᵖ).obj L ⟶ F}
    (hf : S.IsUniformAlmostProIso g c f) {c' : ℕ → ℕ} (hc : c ≤ c') :
    S.IsUniformAlmostProIso g c' f :=
  ⟨hf.1, hf.2.mono hc⟩

/-- **Uniform almost-pro-isomorphisms are almost-pro-isomorphisms.** If every `t l` lies in `m`
and the products `t l * g l` form a compatible system of `p`-power roots, the roots of `t g`, then
a uniform almost-pro-isomorphism from a constant tower is an almost-pro-isomorphism for the root
setup of `t g` (Bhatt, Theorem 4.2(3)). -/
theorem IsUniformAlmostProIso.almostProIsomorphisms {p : ℕ} (hp : 2 ≤ p) {t : ℕ → V}
    (htg : ∀ n, (t (n + 1) * g (n + 1)) ^ p = t n * g n) (ht : ∀ l, t l ∈ S.ideal)
    {f : (Functor.const ℕᵒᵖ).obj L ⟶ F} (hf : S.IsUniformAlmostProIso g c f) :
    (ofCompatibleRoots (ϖ := fun n ↦ t n * g n) hp htg).almostProIsomorphisms ℕᵒᵖ
      (ModuleCat.{v} V) f := by
  -- The root setup of `t g` has a smaller ideal than `S`.
  have hle : (ofCompatibleRoots (ϖ := fun n ↦ t n * g n) hp htg).ideal ≤ S.ideal := by
    rw [ofCompatibleRoots_ideal, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact S.ideal.mul_mem_right _ (ht l)
  refine ⟨isAlmostProZero_of_forall_isAlmostZero fun j ↦ ?_, hf.2.isAlmostProZero hp htg ht⟩
  -- Each term of the kernel tower embeds into the kernel of the corresponding component of `f`.
  have hinj : Function.Injective ((kernel.ι f).app j).hom :=
    (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance j)
  have hker (x : (kernel f).obj j) : (f.app j).hom (((kernel.ι f).app j).hom x) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app, kernel.condition,
      NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hS : S.IsAlmostZero ((kernel f).obj j) :=
    (hf.1 j.unop).of_injective (f := LinearMap.codRestrict _ _ hker) fun x y hxy ↦
      hinj (congrArg Subtype.val hxy)
  exact isAlmostZero_iff_le_annihilator.mpr (hle.trans (isAlmostZero_iff_le_annihilator.mp hS))

end UniformAlmostProIso

end TauCeti.Almost.BasicSetup
