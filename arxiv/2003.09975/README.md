# The Distributive Full Lambek Calculus with Modal Operators (`arXiv:2003.09975v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical and statement adjustments identified in the compiled LaTeX source (`Rogozin.tex`, `arXiv:2003.09975v3`, 2020-05-31) during formalization, together with concrete counterexamples on genuine structures and the amended formulations used in `Papers/arxiv_2003_09975/`. Under `aiml20.cls`, all theorem-like environments share a single per-section counter (`2.1`–`2.7`, `3.1`–`3.9`, `4.1`–`4.11`, `5.1`–`5.5`), and `\Appendix` resets the section counter to `0` so appendix items compile as `.1`–`.7` (cited below alongside Appendix A.1–A.7).

---

### 1. Omitted Right-Residual Adjunction Rule (`Rogozin.tex:165-169, 190-194`, Definition 2.1)

- **Printed statement (`Rogozin.tex:165-169, 190-194`)**: In Definition 2.1, the double-line left-residual adjunction rule $\varphi \bullet \theta \vdash \psi \iff \theta \vdash \varphi \setminus \psi$ appears twice (once in the left column and once inverted in the right column), while the symmetric right-residual adjunction $\theta \bullet \varphi \vdash \psi \iff \theta \vdash \psi / \varphi$ is omitted.
- **Note**: Without the right-residual adjunction rule, valid right-residual sequents such as $\mathbf{1} \vdash p / p$ or $(p / q) \bullet q \vdash p$ are not derivable in noncommutative models (for instance, in the complex algebra $\mathcal{F}^+$ of the 3-world left-zero monoid frame in Note 4, where $A \cdot B \ne B \cdot A$), and the Lindenbaum–Tarski quotient (Theorem 3.5, `Rogozin.tex:356-359`) cannot carry a residuated lattice structure.
- **Amended formalization**: `IsSubstructuralModalLogic.rdiv_adj`, `MinimalDerivable.rdiv_to`, and `MinimalDerivable.rdiv_from` (`Papers/arxiv_2003_09975/SyntaxSemantics.lean`) include both adjunctions:
  ```lean
  rdiv_adj : ∀ {φ θ ψ : Formula P}, ⟨.mul φ θ, ψ⟩ ∈ Λ ↔ ⟨φ, .rdiv ψ θ⟩ ∈ Λ
  ```

---

### 2. Unit-Relation Commutativity in Ternary Kripke Frames (`Rogozin.tex:215-216`, Definition 2.2, Items 4–5)

- **Printed statement (`Rogozin.tex:215-216`)**: Definition 2.2 Item 4 states $\forall o \in \mathcal{O}\; (R\, v\, o\, w \iff R\, o\, v\, w)$ alongside Item 5 ($v \le w \iff \exists o \in \mathcal{O}\; R\, v\, o\, w$).
- **Note**: In noncommutative integral residuated lattices (where $\mathbf{1} = \top$), elements of $\mathcal{O}$ need not commute with arbitrary worlds under $R$. Imposing $\forall o \in \mathcal{O}\; (R\, v\, o\, w \iff R\, o\, v\, w)$ makes the sequent $p \bullet (\mathbf{1} \land q) \vdash (\mathbf{1} \land q) \bullet p$ valid on every frame, because whenever $R\, u\, v\, w$ with $u \models p$, $v \in \mathcal{O}$, and $v \models q$, the condition yields $R\, v\, u\, w$.
- **Counterexample**: Consider the 4-element linear order $0 < a < b < 1$ equipped with the associative noncommutative multiplication $1 \cdot x = x \cdot 1 = x$, $0 \cdot x = x \cdot 0 = 0$, $a \cdot a = 0$, $a \cdot b = a$, $b \cdot a = 0$, $b \cdot b = b$, multiplicative unit $\mathbf{1} = 1$, its unique residuals, and $\Box = \Diamond = \operatorname{id}$. This forms a genuine RDMA in which $p = a, q = b$ yields $a \cdot (1 \sqcap b) = a \cdot b = a \not\le 0 = b \cdot a = (1 \sqcap b) \cdot a$, so $p \bullet (\mathbf{1} \land q) \vdash (\mathbf{1} \land q) \bullet p \notin \mathbf{L}_{\mathbf{K}}$ and literal Definition 2.2 Item 4 would contradict Kripke completeness of $\mathbf{L}_{\mathbf{K}}$ (Corollary 4.7).
- **Amended formalization**: `TernaryKripkeFrame` (`Papers/arxiv_2003_09975/SyntaxSemantics.lean`) replaces Item 4 with the standard existential left and right unit conditions `le_iff_exists_unit_rel_right` ($v \le w \iff \exists o \in \mathcal{O}\; R\, v\, o\, w$) and `le_iff_exists_unit_rel_left` ($v \le w \iff \exists o \in \mathcal{O}\; R\, o\, v\, w$).

---

### 3. Second-Coordinate Order Compatibility of $R_\Box$ and $R_\Diamond$ (`Rogozin.tex:218`, Definition 2.2, Item 7; `Rogozin.tex:636-637`, Definition 5.2, Items 4–5)

- **Printed statements (`Rogozin.tex:218`, Definition 2.2 Item 7; `Rogozin.tex:636-637`, Definition 5.2 Items 4–5)**: Both definitions list only the first-coordinate monotonicity laws
  $$u \le v \ \& \ v R_\Box w \implies u R_\Box w, \qquad u \le v \ \& \ u R_\Diamond w \implies v R_\Diamond w,$$
  omitting the second-coordinate laws $u R_\Box w \ \& \ w \le w' \implies u R_\Box w'$ and $u R_\Diamond w \ \& \ w' \le w \implies u R_\Diamond w'$.
- **Note**: In every dual frame $\mathcal{M}_+$ (`Rogozin.tex:492-493`) and dual space $\operatorname{PF}(\mathcal{M})$ (`Rogozin.tex:642-643`), $R_\Box$ is upward closed in its second coordinate ($w \le w' \implies u R_\Box w'$) and $R_\Diamond$ is downward closed in its second coordinate ($w' \le w \implies u R_\Diamond w'$). Consequently, without these two conditions on arbitrary frames and modal bDRL-spaces, the frame isomorphism $\mathcal{F} \cong (\mathcal{F}^+)_+$ (Theorem 4.5, `Rogozin.tex:505`) and spatial isomorphism $\mathcal{X} \cong \operatorname{PF}(\operatorname{ClUp}(\mathcal{X}))$ (Theorem 5.5, `Rogozin.tex:693`) cannot hold.
- **Counterexample**: Let $W = \{0, 1\}$ with $0 \le 1$, $\mathcal{O} = \{0, 1\}$, $R\, x\, y\, z \iff \max(x, y) \le z$, $R_\Diamond = \emptyset$, and $R_\Box = \{(0, 0), (1, 0)\}$. All printed conditions in Definition 2.2 (including Item 7) hold, and $(0, 0) \in R_\Box$ with $0 \le 1$, yet $(0, 1) \notin R_\Box$. In $\mathcal{F}^+ = \operatorname{Up}(W, \le) = \{\emptyset, \{1\}, \{0, 1\}\}$, we have $\kappa(\uparrow 0) = \{1\}$ and $\kappa(\uparrow 1) = \emptyset$, while $[R_\Box]A = \{x \in W \mid 0 \in A\}$ gives $[R_\Box](\{1\}) = [R_\Box](\emptyset) = \emptyset$. Under the dual frame relation $u R_\Box^+ v \iff [R_\Box](\kappa(v)) \subseteq \kappa(u)$ (see Note 7), every pair holds in $(\mathcal{F}^+)_+$ (in particular $(\uparrow 0) R_\Box^+ (\uparrow 1)$ since $[R_\Box](\kappa(\uparrow 1)) = [R_\Box](\emptyset) = \emptyset \subseteq \{1\} = \kappa(\uparrow 0)$), so $|R_\Box^+| = 4 \ne 2 = |R_\Box|$ and $\mathcal{F} \not\cong (\mathcal{F}^+)_+$.
- **Amended formalization**: `TernaryKripkeFrame` (`Papers/arxiv_2003_09975/SyntaxSemantics.lean`) and `ModalBDRLSpace` (`Papers/arxiv_2003_09975/TopologicalDuality.lean`) both include fields `boxRel_mono_right` and `diamondRel_anti_right`.

---

### 4. Right-Residual Kripke Satisfaction Clause (`Rogozin.tex:232`, Definition 2.3, Item 5)

- **Printed statement (`Rogozin.tex:232`)**:
  $$\mathcal{M}, w \models \psi / \varphi \iff \forall u, v \in W \; (R\, u\, w\, v \ \& \ \mathcal{M}, u \models \varphi \implies \mathcal{M}, v \models \psi).$$
- **Note**: The ternary relation arguments $R\, u\, w\, v$ repeat the left-residual ($\varphi \setminus \psi$) clause from Item 4 (`Rogozin.tex:231`) instead of $R\, w\, u\, v$. In the complex algebra construction (`Rogozin.tex:412`), the right residual uses $R\, w\, u\, v$.
- **Counterexample**: Let $W = \operatorname{Fin} 3$ with discrete order $\le = (=)$, unit set $\mathcal{O} = \{0\}$, empty modal relations $R_\Box = R_\Diamond = \emptyset$, and ternary relation $R\, x\, y\, z \iff x \cdot y = z$ for the associative left-zero monoid operation with identity $0$ ($0 \cdot y = y$, $x \cdot 0 = x$, and $x \cdot y = x$ for $x, y \in \{1, 2\}$). With valuation $\vartheta(p) = \{1\}$ and $\vartheta(q) = \{1\}$, we have $R\, 1\, 1\, 1$, so $\mathcal{M}, 1 \models p \bullet q$ and $\mathcal{M}, 1 \models (p \bullet q) / q$. Under the printed clause (`R u w v`), at $w = 2$ the only $u \in \vartheta(q)$ is $u = 1$, and $R\, 1\, 2\, v$ holds only for $v = 1 \cdot 2 = 1 \in \vartheta(p \bullet q)$, so the printed clause falsely yields $\mathcal{M}, 2 \models (p \bullet q) / q$ even though $R\, 2\, 1\, 2$ with $1 \in \vartheta(q)$ and $2 \notin \vartheta(p \bullet q)$, violating soundness of the right-residual adjunction rule.
- **Amended formalization**: `KripkeModel.Forces` (`.rdiv` branch in `Papers/arxiv_2003_09975/SyntaxSemantics.lean`) uses `F.rel w u v`:
  ```lean
  | .rdiv ψ φ => ∀ u v : W, F.rel w u v → Forces M u φ → Forces M v ψ
  ```

---

### 5. Order-Relaxed Modal Back Conditions in Bounded Morphisms (`Rogozin.tex:277`, Definition 2.6, Item 5)

- **Printed statement (`Rogozin.tex:277`)**: Definition 2.6 Item 5 requires strict image equality $f[(R_\nabla)_1(x)] = (R_\nabla)_2(f(x))$ for $\nabla \in \{\Box, \Diamond\}$.
- **Note**: In partially ordered Kripke frames, dual maps $h_+ : \mathcal{M}_{2+} \to \mathcal{M}_{1+}$ (Theorem 4.5, `Rogozin.tex:507-512`) and $\operatorname{PF}(h) : \operatorname{PF}(\mathcal{M}_2) \to \operatorname{PF}(\mathcal{M}_1)$ (Theorem 5.5, `Rogozin.tex:694-713`) satisfy only the standard order-relaxed back conditions $R_\Box(f(x)) \subseteq {\uparrow} f[R_\Box(x)]$ and $R_\Diamond(f(x)) \subseteq {\downarrow} f[R_\Diamond(x)]$, matching the order-relaxed ternary lifting clauses in Definition 2.6 Items 2–4 (`Rogozin.tex:274-276`).
- **Counterexample**: Let $\mathcal{M}_1 = \{0 < a < 1\}$ and $\mathcal{M}_2 = \{0 < 1\}$ with $\cdot = \sqcap$, $\mathbf{1} = 1$, and $\Box = \Diamond = \operatorname{id}$, and let $h : \mathcal{M}_1 \to \mathcal{M}_2$ be the complete RDMA homomorphism $h(0) = 0, h(a) = h(1) = 1$. On the dual frames $\mathcal{M}_{2+} = \{1\}$ and $\mathcal{M}_{1+} = \{a, 1\}$ (with dual order $1 \le_\delta a$ and $u R_\Diamond v \iff u \le v$), the dual map $h_+ : \mathcal{M}_{2+} \to \mathcal{M}_{1+}$ sends $1 \mapsto a$. Then $h_+[(R_\Diamond)_2(1)] = \{a\} \subsetneq \{a, 1\} = (R_\Diamond)_1(h_+(1))$, violating strict equality, whereas $(R_\Diamond)_1(h_+(1)) \subseteq {\downarrow}_{\le_\delta} h_+[(R_\Diamond)_2(1)]$ holds.
- **Amended formalization**: `BoundedMorphism` (`Papers/arxiv_2003_09975/SyntaxSemantics.lean`, inherited by `ContinuousBoundedMorphism` in `Papers/arxiv_2003_09975/TopologicalDuality.lean`) uses `map_boxRel`, `lift_boxRel` ($\exists y,\; x R_\Box y \land f(y) \le y'$), `map_diamondRel`, and `lift_diamondRel` ($\exists y,\; x R_\Diamond y \land y' \le f(y)$).

---

### 6. Filter/Ideal and Set-Builder Typos in Section 3 (`Rogozin.tex:387-391`, Lemma 3.8; `Rogozin.tex:412`)

- `Rogozin.tex:387-391` (Lemma 3.8 setup): prints $b \in \mathcal{F}(\mathcal{L}^\sigma)$ instead of $b \in \mathcal{I}(\mathcal{L}^\sigma)$ in the hypothesis for $a \setminus^\pi b$ (where $y \le b$ ranges over elements below an ideal element), and writes $a \le x'$ instead of $a' \le x'$ in the filter-element product formula for $a \cdot^\sigma a'$. Formalized with the standard filter/ideal hypotheses in `CanonicalExt.filter_mul_eq_sInf`, `CanonicalExt.filter_ideal_ldiv_eq_sSup`, and `CanonicalExt.ideal_filter_rdiv_eq_sSup` (`Papers/arxiv_2003_09975/PerfectResiduated.lean`).
- `Rogozin.tex:412`: $B / A = \{ w \in W \mid \forall u, v \in W \; R\, w\, u\, v \ \& \ v \in A \implies v \in B \}$ writes $v \in A$ in place of $u \in A$ (contrast `Rogozin.tex:232` and `411`). Formalized as `u ∈ A → v ∈ B` in `ComplexUpSet.frameRdiv` (`Papers/arxiv_2003_09975/PerfectResiduated.lean`).

---

### 7. Reversed Dual $\Box$-Relation on $\mathcal{M}_+$ (`Rogozin.tex:492`, Section 4)

- **Printed statement (`Rogozin.tex:492`)**: Defines the dual $\Box$-relation on $\mathcal{M}_+$ by $a R_\Box b \iff \Box \kappa(a) \le \kappa(b)$.
- **Note**: For the Raney isomorphism $\eta(c) = \{u \in \mathcal{J}^\infty(\mathcal{M}) \mid u \le c\}$ to satisfy $\eta(\Box c) = [R_\Box](\eta(c))$ (Theorem 4.5, `Rogozin.tex:506`), we require $a R_\Box b \iff \Box \kappa(b) \le \kappa(a)$.
- **Counterexample**: On the 3-element chain $\mathcal{M} = \{0 < a < 1\}$ with $\cdot = \sqcap$, $\mathbf{1} = 1$, and $\Box = \Diamond = \operatorname{id}$, we have $\mathcal{J}^\infty(\mathcal{M}) = \{a, 1\}$, $\kappa(a) = 0$, $\kappa(1) = a$, and $\eta(a) = \{a\}$. Under the printed relation $u R_\Box^{\mathrm{rev}} v \iff \kappa(u) \le \kappa(v)$, both $a R_\Box^{\mathrm{rev}} 1$ and $1 R_\Box^{\mathrm{rev}} 1$ hold, yielding $[R_\Box^{\mathrm{rev}}](\eta(a)) = \emptyset \ne \{a\} = \eta(\Box a)$. With the reversed relation $u R_\Box v \iff \Box \kappa(v) \le \kappa(u)$, we have $R_\Box(a) = \{a\}$ and $R_\Box(1) = \{a, 1\}$, giving $[R_\Box](\eta(a)) = \{a\} = \eta(\Box a)$.
- **Amended formalization**: `dualModalFrame` (`Papers/arxiv_2003_09975/DiscreteCompleteness.lean`) defines `boxRel u v := IsPerfectRDMA.box (kappaFun (ofDual v).1) ≤ kappaFun (ofDual u).1`.

---

### 8. Subexponential Exchange Axiom (`Rogozin.tex:588`, Section 4)

- **Printed statement (`Rogozin.tex:588`)**: For $s \in \mathcal{E}$, the exchange axiom of $\mathrm{DSMALC}_\Sigma$ is printed as
  $$\Box_s p \bullet q \dashv \vdash p \bullet \Box_s q.$$
- **Note**: Moving $\Box_s$ from $p$ to $q$ rather than commuting $\Box_s p$ past $q$ does not express substructural exchange (compare Lemma 4.8 Item 1, `Rogozin.tex:537`, which states $\Box p \bullet q \dashv\vdash q \bullet \Box p$).
- **Counterexample**: In the 3-element chain $\{0 < a < 1\}$ with $\cdot = \sqcap$, $\mathbf{1} = 1$, $\Diamond_s = \operatorname{id}$, and $\Box_s(1) = 1$, $\Box_s(a) = \Box_s(0) = 0$ (which satisfies all RDMA, $\mathbf{S4}$, weakening, contraction, and intended exchange axioms), taking $p = 1$ and $q = a$ gives $\Box_s p \bullet q = 1 \sqcap a = a$ whereas $p \bullet \Box_s q = 1 \sqcap 0 = 0$, so $\Box_s p \bullet q \vdash p \bullet \Box_s q$ fails. Conversely, in a noncommutative RDMA with $\Box_s = \operatorname{id}$ (such as the complex algebra of the 3-world left-zero monoid frame from Note 4 with $R_{\Box_s} = R_{\Diamond_s} = (=)$), $\Box_s p \bullet q = p \bullet q = p \bullet \Box_s q$ holds trivially while $\Box_s p \bullet q = p \bullet q \ne q \bullet p = q \bullet \Box_s p$.
- **Amended formalization**: `DSMALCDerivable.box_exch_left` and `DSMALCDerivable.box_exch_right` (`Papers/arxiv_2003_09975/PolymodalSubexponential.lean`) formalize $\Box_s \varphi \bullet \psi \vdash \psi \bullet \Box_s \varphi$ and $\psi \bullet \Box_s \varphi \vdash \Box_s \varphi \bullet \psi$.

---

### 9. Ternary Monotonicity, Residual Inclusion, and Unit-Law Scope in bDRL-Spaces (`Rogozin.tex:618-622`, Definition 5.1, Items 2, 3, and 5)

- `Rogozin.tex:618-619` (Item 2): prints "$x \le y$ implies ... $R(u, v, y)$ implies $R(u, v, x)$" (antitone in the third coordinate), reversing the upward monotonicity of Definition 2.2 Item 3 (`Rogozin.tex:214`) and of the dual space relation $A \bullet B \subseteq C$. Formalized as monotone in the third coordinate in `BDRLSpace.rel_mono_right` (`Papers/arxiv_2003_09975/TopologicalDuality.lean`).
- `Rogozin.tex:620` (Item 3): $\{ z \in X \mid R[B, z, -] \}$ omits the inclusion $\subseteq A$ (contrast the preceding expression $\{ z \in X \mid R[z, B, -] \subseteq A \}$ on the same line). Formalized as `{z : X | ∀ b ∈ B, ∀ w : X, rel b z w → w ∈ A}` in `relSetLdiv` and `BDRLSpace.isClopen_relSetLdiv` (`Papers/arxiv_2003_09975/TopologicalDuality.lean`).
- `Rogozin.tex:622` (Item 5): "$E$ is upwardly closed cloped such that if $A$ is clopen then $R[E, A, -] = R[A, E, -] = A$" applies to upwardly closed clopen sets $A \in \operatorname{ClUp}(\mathcal{X})$ (since $R[E, A, -]$ is always upward closed by `rel_mono_right`). Formalized for `A : ClopenUpperSet X` in `BDRLSpace.relSetMul_unitSet_left` and `BDRLSpace.relSetMul_unitSet_right` (`Papers/arxiv_2003_09975/TopologicalDuality.lean`).

---

### 10. Priestley Space and Priestley Map Definition (`Rogozin.tex:738-748`, Appendix Definition .1 / A.1)

- **Printed statements (`Rogozin.tex:738-748`)**: Defines a Priestley space as having a "bounded partial order", omits "upwardly closed" from the Priestley separation axiom ("there exists a clopen $U \subseteq X$ such that $x \in U$ and $y \notin U$"), and requires a Priestley map to preserve bounds.
- **Note**: The prime filter spectrum $\operatorname{PF}(L)$ of a bounded distributive lattice need not be a bounded poset, and total order-disconnectedness requires separating $x \not\le y$ by a clopen *upper* set $U$; Priestley morphisms are continuous order-preserving maps without bound preservation.
- **Counterexample**: For $L = \mathrm{Bool} \times \mathrm{Bool}$, $\operatorname{PF}(L)$ consists of two incomparable prime filters (the two coordinate projections) and has neither a bottom nor a top element.
- **Amended formalization**: Uses standard Mathlib `CompactSpace`, `PartialOrder`, `PriestleySpace`, and `ContinuousOrderHom` (`Papers/arxiv_2003_09975/PriestleyDuality.lean`, establishing Theorem .2 / Appendix A.2 via `priestleyDualityEquiv`).

---

### Compiling Lean Verification of the Note 4 Counterexample

```lean
import Papers.arxiv_2003_09975.SyntaxSemantics

namespace Papers.arxiv_2003_09975.Counterexamples

/-- Three-world discrete poset $\{0, 1, 2\}$ with identity `e = 0` and non-identity worlds `a = 1`, `b = 2`. -/
inductive W3 | e | a | b deriving DecidableEq

instance : PartialOrder W3 where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := h1

/-- Left-zero semigroup with adjoined identity `e` on `W3`:
`e * y = y`, `x * e = x`, and `x * y = x` for `x, y ∈ {a, b}`. -/
def leftZeroMul : W3 → W3 → W3
  | .e, y => y
  | x, .e => x
  | x, _ => x

/-- Genuine `TernaryKripkeFrame` on `W3` with discrete order and `R x y z ↔ leftZeroMul x y = z`. -/
def leftZeroFrame : TernaryKripkeFrame W3 where
  rel x y z := leftZeroMul x y = z
  boxRel _ _ := False
  diamondRel _ _ := False
  unitSet := {.e}
  box_mul_comm _ h := False.elim h
  rel_assoc u w u' v' := by
    cases u <;> cases w <;> cases u' <;> cases v' <;> simp [leftZeroMul]
  rel_anti_left h hle := hle ▸ h
  rel_anti_mid h hle := hle ▸ h
  rel_mono_right h hle := hle ▸ h
  le_iff_exists_unit_rel_right v w := by
    cases v <;> cases w <;> simp [LE.le, leftZeroMul]
  le_iff_exists_unit_rel_left v w := by
    cases v <;> cases w <;> simp [LE.le, leftZeroMul]
  unitSet_upper _ _ hle h := hle ▸ h
  boxRel_anti_left _ h := False.elim h
  boxRel_mono_right h _ := False.elim h
  diamondRel_mono_left _ h := False.elim h
  diamondRel_anti_right h _ := False.elim h

/-- Kripke model on `leftZeroFrame` with `ϑ p = {a}` and `ϑ q = {a}`. -/
def leftZeroModel : KripkeModel leftZeroFrame (Fin 2) where
  val
    | 0 => ⟨{.a}, fun _ _ hle h1 ↦ hle ▸ h1⟩
    | 1 => ⟨{.a}, fun _ _ hle h1 ↦ hle ▸ h1⟩

/-- Under the repaired right-residual satisfaction clause (`R w u v`), `(p • q) / q` holds at `a`
and fails at `b`, whereas the printed clause (`R u w v`) falsely holds at `b`. -/
example :
    leftZeroModel.Forces .a (.rdiv (.mul (.var 0) (.var 1)) (.var 1)) ∧
    ¬ leftZeroModel.Forces .b (.rdiv (.mul (.var 0) (.var 1)) (.var 1)) ∧
    (∀ u v : W3, leftZeroFrame.rel u .b v →
      leftZeroModel.Forces u (.var 1) →
      leftZeroModel.Forces v (.mul (.var 0) (.var 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hrel hu
    cases hu
    cases v <;> simp [leftZeroFrame, leftZeroMul] at hrel
    exact ⟨.a, .a, rfl, rfl, rfl⟩
  · intro h
    obtain ⟨u, v, hrel, hu, hv⟩ := h .a .b rfl rfl
    cases hu; cases hv
    simp [leftZeroFrame, leftZeroMul] at hrel
  · intro u v hrel hu
    cases hu
    cases v <;> simp [leftZeroFrame, leftZeroMul] at hrel
    exact ⟨.a, .a, rfl, rfl, rfl⟩

end Papers.arxiv_2003_09975.Counterexamples
```

## Source & Attribution

- **Title**: *The Distributive Full Lambek Calculus with Modal Operators*
- **Author(s)**: Daniel Rogozin
- **Copyright**: Copyright © 2020 Daniel Rogozin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.09975v3 (`arXiv:2003.09975v3`, 2020-05-31; canonical landing page https://arxiv.org/abs/2003.09975); arXiv math.LO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 and the Appendix of Daniel Rogozin, *"The Distributive Full Lambek Calculus with Modal Operators"* (`arXiv:2003.09975v3`, 2020-05-31, `Rogozin.tex`). Every theorem is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Priestley spaces, residuated lattices, and complete-primeness structures from `Mathlib` and `PaperLib`.

Minor typographical and statement adjustments in the compiled source text (and their amended formulations) are documented with verified counterexamples in `## Formalization Notes`.

## Module Structure

Lean module root: `Papers.arxiv_2003_09975` (`Papers/arxiv_2003_09975/*.lean`, `namespace Papers.arxiv_2003_09975`).

| Paper Section (`Rogozin.tex`) | Module | Main Contents & Key Results |
|:--- |:--- |:--- |
| Section 2 (`lines 105–296`) | [`SyntaxSemantics.lean`](Papers/arxiv_2003_09975/SyntaxSemantics.lean) | Formula language, substructural modal calculus $\mathbf{L}_{\mathbf{K}}$ (`minimalLogic`), ternary Kripke frames (`TernaryKripkeFrame`) and models (`KripkeModel`), soundness (`isSubstructuralModalLogic_classLog`), and bounded morphisms / $p$-morphisms (`BoundedMorphism`, `IsPMorphism.frameLog_subset`, `FrameIso.frameLog_eq`). |
| Appendix, Part 1 (`lines 731–780`) | [`PriestleyDuality.lean`](Papers/arxiv_2003_09975/PriestleyDuality.lean) | Prime filter spectrum of bounded distributive lattices (`PrimeSpectrumBDL`), spatial and categorical Priestley duality (`priestleyDualityEquiv`), and Raney characterization of perfect distributive lattices (`IsPerfectDistribLattice`, `kappaIso`, `raneyOrderIso`). |
| Appendix, Part 2 (`lines 782–839`) | [`CanonicalExtension.lean`](Papers/arxiv_2003_09975/CanonicalExtension.lean) | Canonical extensions of bounded distributive lattices (`IsCanonicalExtension`, `CanonicalExt`), existence and uniqueness (`IsCanonicalExtension.uniqueOrderIso`), lower and upper operator extensions (`lowerExtension`, `upperExtension`), and smoothness of $\Box$ and $\Diamond$. |
| Section 3, Part 1 (`lines 298–365`) | [`ResiduatedModalAlgebra.lean`](Papers/arxiv_2003_09975/ResiduatedModalAlgebra.lean) | Distributive residuated lattices (`DistribResiduatedLattice`), prime filter product lemma (`setMulUp`, `filterMul`, `setMul_subset_pfilter_iff`, `exists_isPrime_filterMul_subset`), residuated distributive modal algebras (`RDMA`), Birkhoff HSP varieties (`VarietyRDMA`, `IsRDMAVariety`, `isRDMAVariety_iff_equational`), Lindenbaum–Tarski theorem (`lindenbaum_tarski_iff`), and complete lattice dual isomorphism between logics and varieties (`logicVarietyOrderIso`). |
| Section 3, Part 2 (`lines 367–444`) | [`PerfectResiduated.lean`](Papers/arxiv_2003_09975/PerfectResiduated.lean) | Perfect distributive residuated lattices (`IsPerfectDistribResiduatedLattice`), canonical extension residuated structure (`CanonicalExt.instIsPerfectDistribResiduatedLattice`), and discrete duality for distributive residuated lattices (`perfectDRL_iso_complex_dual`, `residuatedFrame_iso_dual_complex`). |
| Section 4, Part 1 (`lines 446–512`) | [`DiscreteCompleteness.lean`](Papers/arxiv_2003_09975/DiscreteCompleteness.lean) | Perfect RDMAs (`IsPerfectRDMA`), canonicity of the RDMA variety (`CanonicalExt.instIsPerfectRDMA`), complex algebras (`ComplexUpSet.complexRDMA`), and discrete duality on objects and morphisms (`kripkeFrame_iso_dual_complex`, `perfectRDMA_iso_complex_dual`). |
| Section 4, Part 2 (`lines 507–533`) | [`KripkeCompleteness.lean`](Papers/arxiv_2003_09975/KripkeCompleteness.lean) | Categorical discrete duality (`dualEquiv_PerfectRDMACat_KripkeFrameCat`) and Kripke completeness of canonical logics (`canonical_isKripkeComplete`) and $\mathbf{L}_{\mathbf{K}}$ (`minimalLogic_isKripkeComplete`). |
| Section 4, Part 3 (`lines 534–573`) | [`SubexponentialCompleteness.lean`](Papers/arxiv_2003_09975/SubexponentialCompleteness.lean) | Canonicity (`isCanonicalLogic_logicPlus_storageSequents`) and Kripke completeness (`isKripkeComplete_logicPlus_storageSequents`) for storage and structural sequent extensions of $\mathbf{L}_{\mathbf{K}}$. |
| Section 4, Part 4 (`lines 575–601`) | [`PolymodalSubexponential.lean`](Papers/arxiv_2003_09975/PolymodalSubexponential.lean) | Subexponential signatures (`SubexpSignature`), polymodal calculus $\mathrm{DSMALC}_\Sigma$ (`DSMALC`), canonical extension (`CanonicalExt.instSubexpRDMA`), discrete duality (`subexpRDMA_iso_complex_dual`), and Kripke completeness (`isCanonical_dsmalc`, `isKripkeComplete_dsmalc`). |
| Section 5 (`lines 603–716`) | [`TopologicalDuality.lean`](Papers/arxiv_2003_09975/TopologicalDuality.lean) | Bounded distributive residuated lattice spaces (`BDRLSpace`), modal bDRL-spaces (`ModalBDRLSpace`), dual algebra (`ClopenUpperSet.dualRDMA`) and dual space (`PrimeSpectrumBDL.dualModalBDRLSpace`), continuous bounded morphisms (`ContinuousBoundedMorphism`, `TKFCat`), and categorical Priestley duality (`dualEquiv_RDMACat_TKFCat`). |
