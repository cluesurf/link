# Computational Ecology and Evolutionary Capability

An isolated solver optimizing one scalar objective inside a fixed state and operator space hits a structural ceiling. Multi-step breakthroughs require intermediate capabilities that carry little immediate reward until composed. Reusable abstractions pay off only when amortized across enough related problems. Active environments must evolve alongside solvers to expose hidden weaknesses, and architectural progress requires controlled interventions rather than passive correlation. This chapter formalizes the computational ecology governing capability libraries, Pareto stepping-stone retention, co-evolving capability-challenge matrices, interventional causal science over solver architectures, and the contrast between fixed-space saturation and open-ended framework expansion.

## Capability Algebra and Discovery Reach

We formalize every verified skill, macro-operator, representation transform, or specialized solver as an explicit capability object rather than an opaque parameter vector.

### Definition 1 (Capability Tuple)

A verified capability is a five-tuple

$$
k = (D, f, C, V, E)
$$

with five structural fields.

- The applicable domain $D$ specifies the class of problems on which the capability is admissible.
- The executable procedure $f$ maps an admissible problem or intermediate state to a candidate output.
- The cost profile $C$ records upfront discovery cost, per-invocation execution cost, memory footprint, and interaction count.
- The independent verifier $V$ certifies whether an output produced by $f$ satisfies the problem constraints without relying on the solver that generated it.
- The evidence record $E$ stores verified evaluation counts, pass rates, and tested domains.

### Definition 2 (Capability Library and Composition Closure)

A capability library $K$ is a finite set of verified capabilities equipped with an acyclic dependency graph. A composite capability $k_c$ depends on a finite subset of existing capabilities and combines their verified outputs. Primitive execution cost tracks the exact underlying work performed by its constituents, while search cost drops because composition collapses multi-step discovery into a single verified edge.

### Definition 3 (Resource-Bounded Discovery Reach)

For a capability library $K$ and a finite computational budget $B$, the resource-bounded discovery reach collects every procedure discoverable and executable within budget $B$ conditioned on $K$.

$$
R_B(K) = \{ f \in \mathcal{F} : \operatorname{Cost}(f \mid K) \le B \}
$$

The conditional cost measures total search and execution work needed to obtain and verify $f$ given library $K$. When every dependency of $f$ already resides in $K$, discovery cost vanishes and only reuse and verification cost remains.

### Proposition 1 (Monotonicity under Cost-Preserving Augmentation)

Suppose adding a verified capability $k$ to $K$ never increases conditional cost for any target procedure $f$.

$$
\operatorname{Cost}(f \mid K \cup \{k\}) \le \operatorname{Cost}(f \mid K) \qquad \forall f \in \mathcal{F}
$$

Then discovery reach is monotone under library augmentation.

$$
R_B(K) \subseteq R_B(K \cup \{k\})
$$

#### Proof

Take any procedure $f$ belonging to $R_B(K)$. Combining the reach membership condition with the non-increasing cost hypothesis gives

$$
\operatorname{Cost}(f \mid K \cup \{k\}) \le \operatorname{Cost}(f \mid K) \le B
$$

Hence $f$ belongs to $R_B(K \cup \{k\})$.

Monotonicity holds only when library overhead stays controlled. If an archive grows without indexing or pruning, selection and branching overhead can raise conditional cost and shrink reach. Exact amortization accounting determines when an abstraction earns its keep.

## Break-Even Abstraction Economics

Abstraction acts as a capital investment in computational structure. Discovering, verifying, and indexing a reusable abstraction imposes an upfront cost before solving a single instance. Net value depends strictly on the reuse horizon $n$.

Consider a family of $n$ structurally related problems. Solving each instance independently incurs cost $c_{\mathrm{base}}$ per problem, yielding baseline expenditure

$$
C_{\mathrm{direct}}(n) = n \, c_{\mathrm{base}}
$$

Discovering and certifying an abstraction $a$ incurs positive upfront cost $C_{\mathrm{discover}}(a)$ and reduces per-problem execution cost to $c_{\mathrm{reuse}}$. Define the per-problem marginal savings

$$
\Delta c = c_{\mathrm{base}} - c_{\mathrm{reuse}}
$$

Total expenditure with abstraction across $n$ problems is

$$
C_{\mathrm{abstract}}(n) = C_{\mathrm{discover}}(a) + n \, c_{\mathrm{reuse}}
$$

Subtracting abstracted expenditure from direct expenditure gives the exact net computational savings

$$
S(n) = C_{\mathrm{direct}}(n) - C_{\mathrm{abstract}}(n) = n \, \Delta c - C_{\mathrm{discover}}(a)
$$

### Theorem 1 (Exact Break-Even Abstraction Threshold)

Assume positive upfront discovery cost and strictly positive per-problem savings.

$$
C_{\mathrm{discover}}(a) > 0, \qquad \Delta c = c_{\mathrm{base}} - c_{\mathrm{reuse}} > 0
$$

Then abstraction achieves strictly positive net computational savings over $n$ problems if and only if

$$
n > \frac{C_{\mathrm{discover}}(a)}{\Delta c}
$$

Consequently, the exact minimum integer problem count achieving strictly positive net savings is

$$
n^* = \left\lfloor \frac{C_{\mathrm{discover}}(a)}{\Delta c} \right\rfloor + 1
$$

#### Proof

Because $\Delta c$ is strictly positive, the strict savings inequality rearranges equivalently to

$$
n \, \Delta c - C_{\mathrm{discover}}(a) > 0 \iff n > \frac{C_{\mathrm{discover}}(a)}{\Delta c}
$$

Define the continuous threshold ratio and its integer floor.

$$
r = \frac{C_{\mathrm{discover}}(a)}{\Delta c}, \qquad m = \lfloor r \rfloor
$$

By definition of the floor function, $r$ satisfies the sharp bracket

$$
m \le r < m + 1
$$

For every integer $n \le m$, we have $n \le r$, which implies

$$
S(n) = n \, \Delta c - C_{\mathrm{discover}}(a) \le 0
$$

When $r$ happens to be an exact integer, evaluating at $n = m$ yields exact break-even neutrality $S(m) = 0$ rather than strictly positive net savings. Conversely, evaluating at $n = m + 1$ uses the strict upper inequality $r < m + 1$ to obtain

$$
S(m + 1) = (m + 1) \Delta c - C_{\mathrm{discover}}(a) = (m + 1 - r) \Delta c > 0
$$

Because $m + 1$ is an integer strictly exceeding $r$ while every integer at most $m$ fails strict profitability, the smallest integer achieving strictly positive net savings is $n^* = m + 1$.

### Corollary 1 (Finite-Horizon No-Amortization Obstruction)

Whenever the problem horizon satisfies $n < n^*$, discovering abstraction $a$ yields non-positive net return, and whenever $n < r$, abstraction strictly wastes compute.

$$
n < n^* \implies S(n) \le 0, \qquad n < r \implies S(n) < 0
$$

Whenever per-problem savings fail to be positive ($\Delta c \le 0$), no finite horizon ever amortizes the discovery cost. In the long-horizon regime where $n$ exceeds $n^*$, relative compute reduction approaches the asymptotic reuse limit

$$
\lim_{n \to \infty} \frac{S(n)}{C_{\mathrm{direct}}(n)} = \frac{\Delta c}{c_{\mathrm{base}}} = 1 - \frac{c_{\mathrm{reuse}}}{c_{\mathrm{base}}}
$$

### Worked Calibration

Consider an abstraction with discovery cost $500$, baseline per-problem cost $100$, and reuse cost $15$. The marginal savings, threshold ratio, and integer break-even count follow immediately.

$$
\Delta c = 100 - 15 = 85, \qquad r = \frac{500}{85} \approx 5.882, \qquad n^* = \left\lfloor \frac{500}{85} \right\rfloor + 1 = 6
$$

At horizon $n = 5$, direct solving spends $500$ while abstracted solving spends $575$, leaving a net loss of $75$. At horizon $n = 6$, direct solving spends $600$ while abstracted solving spends $590$, yielding the first strict net gain of $10$. At horizon $n = 40$, direct cost totals $4000$ against abstracted cost $1100$, giving net savings of $2900$ and relative savings of $72.5\%$, converging toward the asymptotic limit of $85\%$.

This economics explains why autonomous solvers must track reuse frequency before crystallizing macros or new representations. Abstracting one-off tasks wastes bounded compute, while failing to abstract recurring structural families forfeits compounding savings.

## Stepping-Stone Pareto Dominance

Even when an eventual composite capability yields decisive utility, scalar greedy selection routinely destroys the intermediate primitives needed to construct it. Compositional landscapes are deceptive because essential building blocks frequently produce zero reward on their own.

### Definition 4 (Eight-Dimensional Capability Vector)

Every archived capability $k$ is evaluated along an eight-dimensional bounded vector

$$
v(k) = (u, \nu, g, e, c, r, x, \tau) \in [0, 1]^8
$$

The eight coordinates capture distinct evolutionary roles.

- Utility $u$ measures direct task score on active problems.
- Novelty $\nu$ measures behavioral or representational distance from existing archive members.
- Generality $g$ measures breadth across distinct structural families.
- Efficiency $e$ measures normalized inverse compute and memory expenditure.
- Composability $c$ measures clean typed interfaces and structural combinability with other capabilities.
- Reliability $r$ measures consistency across held-out boundary tests.
- Explanatory power $x$ measures description-length reduction over observed dynamics.
- Transferability $\tau$ measures performance retention under structural isomorphism or domain shift.

### Definition 5 (Pareto Dominance and Quality-Diversity Archive)

Capability $k_1$ Pareto-dominates capability $k_2$, written $k_1 \succ k_2$, when every coordinate of $v(k_1)$ is at least as large as the corresponding coordinate of $v(k_2)$ and at least one coordinate is strictly larger.

$$
k_1 \succ k_2 \iff \left( \forall i \in \{1, \dots, 8\} \quad v_i(k_1) \ge v_i(k_2) \right) \land \left( \exists j \in \{1, \dots, 8\} \quad v_j(k_1) > v_j(k_2) \right)
$$

A bounded Pareto stepping-stone archive with capacity $M \ge 8$ maintains the non-dominated frontier while protecting each single-axis champion whenever capacity pruning runs.

### Theorem 2 (Stepping-Stone Escape from Greedy Traps)

There exists a two-step compositional capability landscape on which greedy scalar top-1 selection maximizing immediate utility $u$ remains permanently trapped at a local optimum, whereas a bounded Pareto archive over $v(k)$ preserves zero-utility stepping stones and discovers the global optimum in Generation 2.

#### Proof

Construct a landscape with initial candidate set $K_0 = \{h_{\mathrm{trap}}, p_A, p_B\}$ and binary composition operator $\Phi$.

- The heuristic trap $h_{\mathrm{trap}}$ attains immediate utility $0.25$ through a brittle hardcoded shortcut with low composability ($0.05$) and low novelty ($0.10$). Every composition involving $h_{\mathrm{trap}}$ remains bounded above by utility $0.25$.
- The first stepping stone $p_A$ parses raw problem inputs into a canonical normal form. Alone it solves zero tasks, giving utility $0$, while achieving high composability ($0.95$) and high novelty ($0.90$).
- The second stepping stone $p_B$ solves canonical normal forms exactly. On raw unparsed inputs it solves zero tasks, giving utility $0$, while achieving high composability ($0.92$), high generality ($0.90$), and high transferability ($0.85$).
- Composing the two stepping stones yields the verified composite capability $k_* = \Phi(p_A, p_B)$, which parses raw inputs and solves every instance exactly at global utility $1.00$.

Compare the trajectories of greedy scalar selection and Pareto archive maintenance starting from $K_0$.

Under greedy scalar top-1 selection maximizing $u$, Generation 1 retains only the single highest-utility candidate $h_{\mathrm{trap}}$ and discards both $p_A$ and $p_B$ because $0 < 0.25$. All later generations only have access to $h_{\mathrm{trap}}$ and its non-composable basin, locking the trajectory permanently at the local optimum.

$$
\max_{k \in K_t^{\mathrm{greedy}}} u(k) = 0.25 \qquad \forall t \ge 1
$$

Under Pareto non-dominated archive maintenance over $v(k)$, compare $h_{\mathrm{trap}}$ with both stepping stones. The coordinate strict inequalities

$$
c(p_A) = 0.95 > 0.05 = c(h_{\mathrm{trap}}), \qquad g(p_B) = 0.90 > g(h_{\mathrm{trap}}), \qquad \tau(p_B) = 0.85 > \tau(h_{\mathrm{trap}})
$$

guarantee that $h_{\mathrm{trap}}$ dominates neither $p_A$ nor $p_B$. Moreover, $p_A$ and $p_B$ are mutually non-dominated because $p_A$ leads on composability while $p_B$ leads on generality and transferability. Every element of $K_0$ therefore survives Generation 1. In Generation 2, pairwise composition forms and verifies $k_* = \Phi(p_A, p_B)$, jumping directly to the global optimum.

$$
\max_{k \in K_2^{\mathrm{Pareto}}} u(k) = 1.00 > 0.25
$$

Preserving multidimensional non-dominated diversity acts as a structural prerequisite for discovering multi-step compositions whose constituent primitives carry zero standalone utility.

## Co-Evolving Capability and Challenge Matrices

Evaluating solvers against a fixed benchmark encourages memorization and leaves qualitatively distinct algorithms indistinguishable whenever easy tasks saturate. Co-evolution pairs a population of solvers with an active generator of independently verifiable problem families.

### Definition 6 (Capability-Challenge Matrix)

For an active solver population $\mathcal{A} = \{A_1, \dots, A_m\}$ and a collection of verifiable problem families $\mathcal{P} = \{P_1, \dots, P_r\}$, the performance matrix $M$ has entries

$$
M_{ij} = \operatorname{Score}(A_i, P_j) \in [0, 1]
$$

where each entry is computed under the family's fixed resource budget $B_j$ and certified by its independent verification oracle $V_j$.

### Definition 7 (Minimal-Criterion Distinguishing Generator)

Let $G(\theta, \xi)$ denote a deterministic parameterized generator of problem families indexed by structural parameters $\theta \in \Theta$ (scale, step budget, constraint tightness) and seed $\xi$. A candidate family $P_{\mathrm{new}} = G(\theta, \xi)$ satisfies the minimal criterion for population $\mathcal{A}$ when three conditions hold simultaneously.

1. Independent admissibility holds so that $V_{\mathrm{new}}$ is well-defined and a verified ground-truth solution exists within budget $B_{\mathrm{new}}$.
2. Non-trivial solvability holds so at least one active solver reaches the lower criterion $\alpha_{\min} > 0$.

$$
\max_{i} M_{i,\mathrm{new}} \ge \alpha_{\min}
$$

3. Non-saturation holds so at least one active solver falls at or below the upper criterion $\alpha_{\max} < 1$.

$$
\min_{i} M_{i,\mathrm{new}} \le \alpha_{\max}
$$

### Theorem 3 (Tie-Breaking Separation and Cross-Branch Transfer)

Suppose two solvers $A_i$ and $A_j$ achieve identical scores across every existing family in $\mathcal{P}$, yet possess distinct operational cost curves separated by an admissible parameter vector $\theta_* \in \Theta$.

$$
C_{A_i}(P(\theta_*)) \le B(\theta_*) < C_{A_j}(P(\theta_*))
$$

Then a minimal-criterion distinguishing generator over $\Theta$ selects a verified family $P_{\mathrm{new}} = G(\theta_*, \xi)$ that separates the tied pair.

$$
M_{i,\mathrm{new}} \neq M_{j,\mathrm{new}}
$$

Furthermore, if the cost advantage of $A_i$ stems from a modular verified capability $k_{\mathrm{win}}$ absent from branch $A_j$, transferring $k_{\mathrm{win}}$ onto $A_j$ under verified dependency checks strictly increases $M_{j,\mathrm{new}}$ without regressing prior columns of $M$.

#### Proof

At $\theta_*$, independent admissibility guarantees that $P_{\mathrm{new}}$ admits exact ground-truth solutions within budget $B(\theta_*)$. Solver $A_i$ finishes within budget and passes oracle $V_{\mathrm{new}}$, attaining $M_{i,\mathrm{new}} = 1 \ge \alpha_{\min}$. Solver $A_j$ exceeds budget $B(\theta_*)$ and fails certification, attaining $M_{j,\mathrm{new}} = 0 \le \alpha_{\max}$. Thus $P_{\mathrm{new}}$ satisfies all three minimal-criterion requirements and produces exact separation

$$
|M_{i,\mathrm{new}} - M_{j,\mathrm{new}}| = 1 > 0
$$

When $k_{\mathrm{win}}$ is grafted onto branch $A_j$ with its verified dependencies intact, $A_j$ executes the compressed procedure on $P_{\mathrm{new}}$ at cost $C_{A_i}(P_{\mathrm{new}}) \le B(\theta_*)$, lifting $M_{j,\mathrm{new}}$ from $0$ to $1$. Retaining $A_j$'s existing verified capabilities for earlier families guarantees zero regression across all prior columns of $M$.

Independent admissibility provides the non-negotiable anti-gaming boundary. The challenge generator cannot rewrite $V_{\mathrm{new}}$ or admit unsolvable contradictions, ensuring every observed separation reflects genuine computational advantage.

## Interventional Causal Science over Architectures

Real solver architectures combine interacting representations, search indices, abstractions, and instrumentation flags. In observational archives, benign passenger features frequently co-occur with genuine algorithmic upgrades, producing high passive correlation without any causal contribution. Distinguishing real mechanisms from confounded passengers requires controlled surgical interventions.

### Definition 8 (Architectural Intervention Effect)

Let $A$ be an executable solver architecture parameterized by discrete component switches $z$, and let $D$ be a held-out distribution of verifiable problems evaluated under budget $B$. The causal effect of toggling component $z$ from $z_0$ to $z_1$ is

$$
\Delta I(z) = I_B(A \mid \operatorname{do}(z = z_1), D) - I_B(A \mid \operatorname{do}(z = z_0), D)
$$

In each surgical intervention $\operatorname{do}(z = v)$, switch $z$ is clamped directly to $v$ while every other architectural switch and evaluation seed remains identically fixed.

Three controlled interventional tests characterize any component $z$ relative to a working full architecture $A_{\mathrm{full}}$, a bare baseline architecture $A_{\mathrm{base}}$, a primary held-out domain $D_{\mathrm{src}}$, and an unseen transfer domain $D_{\mathrm{tgt}}$.

- Knockout ablation tests causal necessity inside the full architecture.

$$
\Delta I_{\mathrm{ko}}(z) = I_B(A_{\mathrm{full}} \mid \operatorname{do}(z = 1), D_{\mathrm{src}}) - I_B(A_{\mathrm{full}} \mid \operatorname{do}(z = 0), D_{\mathrm{src}})
$$

- Primary knock-in tests standalone causal sufficiency on the source domain.

$$
\Delta I_{\mathrm{ki}}^{\mathrm{src}}(z) = I_B(A_{\mathrm{base}} \mid \operatorname{do}(z = 1), D_{\mathrm{src}}) - I_B(A_{\mathrm{base}} \mid \operatorname{do}(z = 0), D_{\mathrm{src}})
$$

- Transfer knock-in tests cross-domain generality on held-out transfer tasks.

$$
\Delta I_{\mathrm{ki}}^{\mathrm{tgt}}(z) = I_B(A_{\mathrm{base}} \mid \operatorname{do}(z = 1), D_{\mathrm{tgt}}) - I_B(A_{\mathrm{base}} \mid \operatorname{do}(z = 0), D_{\mathrm{tgt}})
$$

### Theorem 4 (Causal Identifiability under Observational Confounding)

Suppose passive observational logs strongly couple a cosmetic passenger switch $z_{\mathrm{pass}}$ to an active causal mechanism $z_{\mathrm{mech}}$, while solver execution depends only on $z_{\mathrm{mech}}$. Then passive observational correlation $r_{\mathrm{obs}}(z_{\mathrm{pass}}, I)$ can approach $1$, whereas exact surgical interventions force every causal effect of the passenger to vanish.

$$
\Delta I_{\mathrm{ko}}(z_{\mathrm{pass}}) = 0, \qquad \Delta I_{\mathrm{ki}}^{\mathrm{src}}(z_{\mathrm{pass}}) = 0, \qquad \Delta I_{\mathrm{ki}}^{\mathrm{tgt}}(z_{\mathrm{pass}}) = 0
$$

Meanwhile the genuine mechanism retains strictly positive interventional effect under knockout or knock-in.

#### Proof

Let $p$ denote the observational co-occurrence probability between $z_{\mathrm{pass}}$ and $z_{\mathrm{mech}}$. As $p \to 1$, their empirical indicator vectors coincide across logged runs, driving passive correlation toward the true mechanism's correlation.

$$
\lim_{p \to 1} r_{\mathrm{obs}}(z_{\mathrm{pass}}, I) = r_{\mathrm{obs}}(z_{\mathrm{mech}}, I) > 0
$$

Under surgical intervention $\operatorname{do}(z_{\mathrm{pass}} = v)$, the switch $z_{\mathrm{mech}}$ and every other component remain frozen identically across both arms $v \in \{0, 1\}$. Because the solver computation never branches on $z_{\mathrm{pass}}$, both arms produce identical traces and identical verified scores, yielding exact zero difference on knockout, primary knock-in, and transfer knock-in.

Given a significance threshold $\tau > 0$, these three interventional measurements assign every component one of four mutually exclusive verdicts.

- Verdict `spurious_correlation` holds when all three interventional deltas stay at or below $\tau$, regardless of passive correlation.
- Verdict `causally_necessary` holds when knockout ablation exceeds $\tau$ while standalone primary knock-in stays at or below $\tau$, revealing a synergistic dependency on partner components.
- Verdict `causally_sufficient` holds when primary knock-in exceeds $\tau$ while transfer knock-in stays at or below $\tau$, certifying a genuine domain-specific mechanism.
- Verdict `cross_domain_transferable` holds when both primary knock-in and transfer knock-in exceed $\tau$, certifying a domain-general capability principle.

## Fixed-Resource Saturation and Open-Ended Expansion

Long-horizon evolutionary trajectories split sharply between finite optimization inside a static frame and open-ended expansion of the frame itself.

### Theorem 5 (Finite-Space Saturation Bound)

Let $\Omega = (S_0, A_0, \mathcal{P}_0)$ be a fixed finite state space, primitive operator alphabet, and problem-family set under a finite computational budget $B$. Then the ambient universe $\mathcal{F}_{\max}(\Omega, B)$ of distinct verified procedures executable within budget $B$ has finite cardinality $N_{\max} < \infty$. Along any monotone verified library sequence $K_0 \subseteq K_1 \subseteq \dots \subseteq \mathcal{F}_{\max}(\Omega, B)$ with non-decreasing operational intelligence $I_t \in [0, 1]$, single-step capability increments vanish asymptotically

$$
\lim_{t \to \infty} (I_{t+1} - I_t) = 0
$$

and strict increases in discovery reach $|R_B(K_t)|$ occur at most $N_{\max}$ times before reaching exact saturation.

#### Proof

Because $\Omega$ and $B$ are finite, only finitely many distinct bounded execution traces and distinct verified maps over $S_0$ exist, establishing

$$
|\mathcal{F}_{\max}(\Omega, B)| = N_{\max} < \infty
$$

Under cost-preserving monotone library growth, discovery reach cardinality forms a bounded non-decreasing integer sequence.

$$
0 \le |R_B(K_0)| \le |R_B(K_1)| \le \dots \le N_{\max}
$$

An integer sequence bounded by $N_{\max}$ can make at most $N_{\max}$ strict unit jumps, after which discovery reach remains permanently constant. Likewise, $I_t$ is a non-decreasing real sequence bounded above by $1$ and therefore converges to a finite limit $I_\infty \le 1$, forcing $I_{t+1} - I_t \to 0$.

### Proposition 2 (Three Evolutionary Regimes)

Theorem 5 partitions long-horizon capability evolution into three strictly nested dynamical regimes.

1. Variation searches parameter settings and selects among existing operators inside fixed $(S_0, A_0, \mathcal{P}_0)$. It saturates rapidly at the ceiling of fixed primitives.
2. Innovation maintains Pareto stepping-stone diversity and composes verified abstractions within the algebraic closure of $(S_0, A_0)$. It escapes greedy local traps and raises achievable intelligence sharply, while still remaining bounded inside $\mathcal{F}_{\max}(\Omega, B)$.
3. Transformation expands the surrounding framework by co-evolving richer verifiable problem families $\mathcal{P}_{t+1} \supset \mathcal{P}_t$ and lifting the effective ontology $(S_{t+1}, A_{t+1})$ through new representations, causal variables, and higher-order abstractions. Each verified expansion strictly raises the ambient ceiling.

$$
N_{\max}(t) < N_{\max}(t + 1)
$$

Every concrete physical implementation remains subject to finite external memory, time, and energy envelopes. Within any finite physical budget, saturation remains an eventual outer bound, yet open-ended framework expansion lifts the practical capability horizon far beyond what fixed-ontology variation can ever achieve.
