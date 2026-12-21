# I1 obstruction investigation, attempt 01

[Shared board](../BOARD.md) · [Brief](../BRIEF.md) · [Recovery attempt](I2_obstruction_02.md)

## Assignment

| Field | Entry |
| --- | --- |
| Attempt ID and board item | I1_obstruction_01, I1 |
| Agent and date claimed | obstruction, 2026-12-21 |
| Starting revision | `0110369fe1b93810fab1290862ad7383290cf5b4327971776c61b0d8869afd8a`, claim published at `ede2b48` |
| Exact question and method | All four tests under both growth laws. Optimise the full mixture on a witness, compare statistically equivalent subexperiments, and test bounded deterministic scalar integral oracles. |
| Dependencies and their verification status | Frozen definitions. F1 is unverified and used conditionally for general comparisons only. No dependence on constructive attempts. |

## Claims

All mathematical assertions in each subsection share its **sketch** status. No formal proof or independent audit is claimed. The families below serve only as witnesses to quantified impossibility statements. For each witness the entire array indexed by integers n ≥ 1, M ≥ 2 is fixed before evaluating the two growth laws. All spaces may be placed in disjoint components of a common measurable space.

Write $e=e_n^\star$, $S=1-e$ and $B$ for the frozen mixture converse. The definitions of optimal risk and mixture are unchanged.

| Claim ID | Exact statement, quantifiers and assumptions | Label | Argument or evidence | Dependencies |
| --- | --- | --- | --- | --- |
| I1.1 | For every exponential rate the full optimised mixture can halve the success exponent. Even the entire scalar array of B values cannot determine that exponent. | sketch | Exact simplex and order optimisation below | Frozen definitions only |
| I1.2 | For every fixed integer k ≥ 2, knowledge of every ≤ k-label subexperiment up to statistical equivalence fails tests 1 and 4 in both regimes and tests 2 and 3 in the exponential regime. | sketch | Matching moments and survival counts below | Frozen definitions, elementary CLT only for a boundary calculation |
| I1.3 | No uniformly finite number of adaptive deterministic scalar local integrals suffices even for any constant-factor lower approximation of e at n = M = 2 in the oracle model below. | sketch | Exact matched transcripts and reliability scales | Frozen definitions and finite linear algebra |
| I1.4 | For normalised bounded queries, no finite-tolerance procedure terminating on every input can meet test 1 without further information. On the binary witness, a positive scale or zero flag permits recovery at logarithmically many queries. | sketch | Zero-input continuity and geometric bins | I1.3 witness |

## I1.1. Full order and weight optimisation

For any $0<\rho<1$, a single observation under label i is either i, with probability $1-(1-\rho)^{1/n}$, or the same symbol $*$ under all labels. On the product space one common atom has mass $1-\rho$ and each label has private mass $\rho$. The common atom permits at most $1/M$ correct identification for at least one label. Uniform guessing there and exact identification elsewhere give
$$S=\rho+(1-\rho)/M.$$

Let $t=1-\varepsilon$ and $s=\lambda-1>0$. For $w_i>0$ the forward term is
$$F_i=t\left(\frac{t}{1-\rho+\rho w_i^{-s}}\right)^{1/s}.$$
For $w_i=0$ it is zero by singularity on private mass. The reverse divergence is infinite unless $w_i=1$. In the latter case the reverse contribution is $1-\varepsilon^{s/(1+s)}\le t$.

Define $D(b\Vert r)=b\log(b/r)+(1-b)\log((1-b)/(1-r))$. Choose the unique $\beta\in(\rho,1)$ with
$$D(\beta\Vert\rho)=(1-\beta)\log M,$$
by strict increase on the left and strict decrease on the right. Set $t_*=M^{\beta-1}$. Weighted arithmetic-geometric means give, simultaneously for all s,
$$1-\rho+\rho w_i^{-s}\ \ge\ \left(\frac{1-\rho}{1-\beta}\right)^{1-\beta}\left(\frac{\rho w_i^{-s}}{\beta}\right)^\beta=t_*w_i^{-s\beta}.$$
At $t=t_*$ each optimised summand is at most $t_*w_i^\beta$, including the reverse and boundary cases. Concavity gives total at most $t_* M^{1-\beta}=1$ for every common w. Equality holds at uniform weights and
$$s=\frac{\log[\beta(1-\rho)/(\rho(1-\beta))]}{\log M}>0.$$
At that same choice any $t>t_*$ violates feasibility by strict increase of the forward terms. Consequently **$1-B=t_*$ exactly**, without assuming symmetry of an optimiser or imposing a common order in the upper bound.

With $\rho=1/M$ the equation becomes
$$(2\beta-1)\log M=H(\beta)+(1-\beta)\log(1-1/M),$$
where $H$ is binary entropy in nats. Thus $\beta\to1/2$, $1-B\sim\sqrt{2/M}$ and $S\sim2/M$. In particular $(1-B)/\sqrt S\to1$. Under exponential growth at every $\gamma>0$, both lower and upper success exponents are $\gamma/2$ for B and $\gamma$ for e. This excludes any valid lower bound T satisfying $1-T\ge e^{-o(n)}(1-B)$ on this array, including exact tensorisation and every relaxation $T\le B$. Both growth laws have strong converse at every positive rate, no reliable rates, and zero error exponents on this array. Linear success exponents vanish as well.

### Loss of information in reducing the mixture to a scalar

For $M\ge4$, put $K=\lfloor\sqrt M\rfloor$ and $\beta=1-\log K/\log M$. Choose the unique $0<\rho<\beta$ satisfying $D(\beta\Vert\rho)=\log K$, using strict decrease in $\rho$. This gives $1-B=1/K$. As $M\to\infty$, $\beta\to1/2$, $\rho\to0$, and
$$\beta\log(1/\rho)=\log K+H(\beta)+(1-\beta)\log(1-\rho).$$
Since $2\log K-\log M=o(1)$, one gets $\rho\sim1/(4M)$ and $S\sim5/(4M)$.

Alternatively partition labels into blocks of maximal size K and deterministically report the block. Then $S=1/K$ by uniform guessing on each block and averaging on the largest block. For mass u on a block each of its forward suprema is $tu$, including u = 0 by singularity. The reverse contribution can matter only at u = 1, where it is at most t. Hence the optimised sum is $tK$ by putting all weight on a largest block, so again $1-B=1/K$. Use identical experiments for $M<4$. The arrays of B agree everywhere while the exponential success exponents of e are respectively $\gamma$ and $\gamma/2$. No procedure given those scalars alone can recover test 3. A successful test on both arrays must distinguish the two types of uncertainty. Their one-observation maximal pairwise overlap already does so, being strictly below one for private reveals and one on repeated blocks. This suffices on the promised pair only. Any general recovery must use information beyond the scalar B.

## I1.2. Bounded subexperiment information

**Oracle.** Fix k ≥ 2. All labelled restrictions to J of size at most k are available up to exact statistical equivalence, meaning mutual simulation via randomised kernels independent of the true label in J. This retains the entire testing behaviour within each J, even after any number of i.i.d. repetitions. It does not retain simultaneous identifications of sample points across restrictions or integrals against a common reference using omitted labels. All downstream operations are allowed.

**Witness.** Under i draw a latent $q\in[0,1]$ from a common law, then return a subset containing i and independently include every other label with probability q. The subset alone is observed. The probability of each subset containing i is the same for every candidate i in that subset, by integrating $q^{|A|-1}(1-q)^{M-|A|}$. For a restriction to J, retaining only $A\cap J$ is sufficient. Conditional on this nonempty subset the remaining elements have a law independent of the true label within it, by the same likelihood identity. Thus the restricted experiment is determined up to equivalence by the first $|J|-1$ moments of q, using the binomial expression on J.

On n draws the common intersection contains the truth. All its labels have equal likelihood. A uniform guess in the intersection has equal success under each label by permutation symmetry, and no rule can exceed this success on average over labels by pointwise maximisation. This gives the original minimax S without assuming a prior. Conditional on the draws of q let $u=\prod_{j=1}^n q_j$. The surviving count is $1+\mathrm{Binomial}(M-1,u)$, so by integrating its probability generating function
$$S=\mathbb E f_M(u),\qquad f_M(u)=\frac{1-(1-u)^M}{Mu},\qquad f_M(0)=1.$$
In particular $f_M(u)\le\min(1,1/(Mu))$ for $u>0$ and $1-f_M(u)\le(M-1)u$.

**Matching.** Take $0=x_0<x_1=a<\cdots<x_k=1$ and
$$c_i=(-1)^k/\prod_{j\ne i}(x_i-x_j).$$
These alternate in sign starting positive and annihilate polynomials of degree less than k by comparing the leading coefficients in Lagrange interpolation. Positive and negative parts normalised by their equal masses define $\nu_A,\nu_B$ matching the first $k-1$ moments. A has atom p > 0 at zero and B is supported on $[a,1]$ with positive mass at a. The kth moments differ by the same interpolation identity.

**One fixed pair of arrays.** For $M>n^2$ use the respective $\nu$ directly. Otherwise use $(1-\theta_n)\delta_1+\theta_n\nu$ where $\theta_n=\min(1,c\log n/n)$ and $0<c<1/(1/a-1)$. Restricted data agree at every $(n,M)$.

* Exponential growth eventually uses the undiluted part. On A, $e\le(1-p)^n$ since a single zero leaves a singleton. On B, $S\le a^{-n}/M$. For $\gamma> -\log a$ the two error exponents have respectively positive liminf and limit zero, while the success exponents have respectively limit zero and positive liminf. Both lower and upper limits are incompatible in both comparisons. Any prescribed positive rate is covered by choosing $a>e^{-\gamma}$ before fixing the array.
* More precisely let $d=\mathbb E_{\nu_B}[-\log q]>0$. For rates below d on B, $Mu\to0$ in probability by the law of large numbers, giving $e\to0$. Above d, $Mu\to\infty$ in probability, giving $e\to1$. At d, if the log has positive variance, the central limit theorem applied to $\log(Mu)$ gives asymptotic mass $1/2$ above $n^{1/4}$ and $1/2$ below $-n^{1/4}$, so $S\to1/2$. With zero variance $Mu\to1$, hence $S\to1-e^{-1}$. Thus the reliable and strong sets on B are $(0,d)$ and $(d,\infty)$, with neither boundary included. On A they are all positive rates and the empty set.
* Linear growth eventually uses dilution. On A, $e\le(1-p\theta_n)^n\le n^{-cp}$ eventually. On B,
$$ S\le\frac{(1+\theta_n(1/a-1))^n}{M}\le\frac{n^{c(1/a-1)}}{M}\longrightarrow0.$$
Hence the two arrays have opposite limit sets at every positive linear rate. In both regimes the matched data force the same output, incompatible even with test 1 since one admissible interval approaches zero and the other approaches one. No positive constant multiple of e can be guaranteed by a valid lower bound from this information, since its output is at most the vanishing risk on A.

**Recovery.** The oracle must be enriched enough to distinguish this pair. One more moment via a $(k+1)$-label restriction separates the promised alternatives when $M>k$ and the dilution gives positive weight to $\nu$. In general no fixed next arity works by repeating the construction. For the entire subset witness, moments through $M-1$ suffice since $f_M$ is a polynomial of degree $M-1$ and $\mathbb E u^j=(\mathbb E q^j)^n$. This last identity only accounts for the lost information in the witness. It supplies no general tensorisation.

Linear test 3 is automatic for every valid lower bound since uniform guessing gives $S\ge1/M$. Linear test 2 is information-theoretically recoverable from binary restrictions. If $h_{ij}$ denotes the overlap integral of the minimum of the two n-sample densities, and $h=\max_{i\ne j}h_{ij}$, then
$$h/2\le e\le(M-1)h.$$
For any rule, errors under i and j sum to at least their overlap by pointwise comparison since the two decisions sum to at most one. A maximum likelihood rule errs under i only where some rival has at least its likelihood, a region costing at most the corresponding overlap. Thus $h/2$ has the same lower and upper error exponents for subexponential M, including simultaneous exact zeros. This use of product overlap is a statement of information sufficiency only. See [I2](I2_obstruction_02.md) for a single-observation alternative.

## I1.3. A scalar integral lower bound

**Oracle.** At fixed n = M = 2 a deterministic algorithm is given a fixed dominating probability $\mu$ and may ask at most k scalar queries. An answer is the exact integral
$$\int \phi(x,r_0(x),r_1(x))\,d\mu(x),\qquad r_j=dR_j/d\mu,$$
for an arbitrary measurable function chosen from earlier answers and public data. Initially take real-valued functions integrable on each of the finitely many density levels used below. This includes expectations under either law or the canonical mixture, and all real computations between queries are free. A complex scalar costs two real scalars. There is no other access to the unknown laws. A parameterised integral evaluated at k parameter choices uses k queries. Supplying its whole graph, an exact extremum over infinitely many parameters, or a nonlocal functional of the density as a single answer is outside this model.

**Binary construction.** The observation consists of an auxiliary uniform coordinate vector x, independent of the label before the bit is generated, and a bit agreeing with the true label with probability $1-r(x)$, where $0<r(x)\le1/2$. The common reference is the law of x times a fair bit, exactly the equally weighted mixture. Its two densities are the two possible permutations of $(2r(x),2(1-r(x)))$. Put $r(x)=r_i=16^{-i}$ with probabilities $\pi_i$, $1\le i\le d$. On two draws the maximum likelihood decision follows the bit of smaller error, breaking reliability ties by taking the first draw. It attains equal errors under the labels, hence is minimax by comparison to the uniform average of the two errors. Therefore
$$e(\pi)=\sum_{i,j}\pi_i\pi_j\min(r_i,r_j)
=\sum_{i,j}z_i z_j4^{-|i-j|},\qquad z_i=\pi_i\sqrt{r_i}.$$
Use $\pi_i=4^i/\sum_{j=1}^d 4^j$ so $z_i=H/d$ for $H=\sum_i z_i$. Row sums of the displayed kernel are at most $1+2\sum_{j\ge1}4^{-j}=5/3$. Thus
$$e(\pi)\le \frac{5H^2}{3d}.$$

**Matching the transcript.** For each query, compute its answer as the average under $\pi$ of its d answers with r held constant at each level. Temporarily call this the simulated transcript. After at most k queries, keep those k expectations and H fixed. Some probability $\pi'$ with support size at most $k+2$ matches all of them. Indeed the vectors of constant-level answers augmented by $\sqrt{r_i}$ and 1 are in dimension at most $k+2$. While there are more active levels, a nonzero linear dependence allows variation of the coefficients preserving all answers and normalisation until one weight vanishes. Then
$$e(\pi')\ge\sum_i(\pi'_i\sqrt{r_i})^2\ge\frac{H^2}{k+2}.$$

To realise both transcripts including dependence on the sample location, take x in $[0,1]^I$ with the product sigma algebra and uniform product probability for any uncountable index set I. Every query at each fixed density level and bit depends on only countably many coordinates. Indeed the sets depending on countably many coordinates form a sigma algebra containing the cylinders, and the real Borel sigma algebra has a countable generator. Choose a coordinate outside the combined countable set. Partition this uniform coordinate into intervals of lengths $\pi_i$, or $\pi'_i$ for the other law, to select $r(x)$. By independence each realised integral equals its simulated answer. Every finite prefix is realisable, so the adaptive simulation is legitimate. A bounded number of point reads of density versions can also be answered identically by modifying those versions on measurable null sets containing the queried points, for example the union of slices at their selected coordinate values.

The same simulation for integrable queries on the ordinary unit interval follows from the atomless partition theorem of [Dvoretzky, Wald and Wolfowitz, Theorem 1, p. 256](https://pmc.ncbi.nlm.nih.gov/articles/PMC1063176/pdf/pnas01553-0040.pdf). Apply it to Lebesgue measure and the finite family of signed measures with densities given by the constant-level query functions and constant assignment probabilities. This citation supplies an alternative to the fresh-coordinate argument. For nonnegative extended queries on the product space match the finite answers as above and mix $\pi'$ with any small positive fraction of $\pi$ to preserve every infinite answer. The lower bound for its risk loses at most the squared remaining fraction, which tends to one.

**Consequence.** A valid lower bound on both inputs is at most $e(\pi)$, while test 1 on the second demands at least $e(\pi')/2$. Hence $k+2\ge3d/10$ is necessary, with the same conclusion by a limit for extended queries. Taking d arbitrarily large excludes every finite k independent of the laws, even with exact arithmetic. More generally the worst guaranteed ratio to e is zero. For the first input $H=d/\sum_{j=1}^d4^j$, and the diagonal bound also gives $e(\pi)\ge H^2/d$, so $\log(1/e(\pi))=\Theta(d)$. This gives a linear lower bound in the number of bits of small-probability scale. It does **not** disprove polynomial work in a precision parameter.

The same argument embeds into every $M\ge2$ at n = 2 by adding distinct private deterministic symbols for all additional labels. These do not affect e, as the original pair is still a restriction and the new labels can be identified exactly. The fixed reference may give the original component mass $2/M$ and each new symbol $1/M$ so it remains the uniform mixture. The added integrals contain no unknown information. This embedding gives no asymptotic query lower bound for either growth law.

## I1.4. Precision and recovery on the binary witness

Consider only bounded scalar queries of absolute integrand at most one in the preceding fixed reference model. Answers can be adversarial within a requested positive absolute tolerance. A deterministic procedure required to meet test 1 on every input must terminate even when $r=0$ everywhere. Follow its exact zero-risk-input transcript. For any finite number of such queries, changing the reliability to $1/2$ on a set of positive measure $\eta$ changes each integral by at most $2\eta$. Choose $\eta$ below half the smallest requested tolerance. The same transcript remains possible but the two-draw risk is now $\eta^2/2$ by the minimum formula. No common answer is valid. This proves the need for further information or nonuniform termination in this oracle. At the perturbed risk scale e, a transcript distinguishing zero needs some tolerance below $2\sqrt{2e}$ in this construction. This argument does not apply to exact zero flags, relative precision near zero, unbounded integrands or a symbolic answer in terms of unknown inputs.

Conversely on **this binary witness class** with any measurable $r\in[0,1/2]$, it suffices to know a zero flag and, when positive, a power of two $m/2\le L\le m=\mathbb E r$. An exact m read gives both. With a zero flag, geometrically increasing precision for m can supply such an L up to adjusting the constant factor. Since $\min(r,r')\ge 2rr'$, $e\ge 2m^2$ for independent copies. Let $\delta=L^2/8\le e/16$ and use the levels $b_j=\delta(5/4)^j\le1/2$, with $b_{-1}=0$. Round r downward to the preceding level or to zero. For each level obtain a certified lower estimate $v_j$ clipped at zero of $\Pr(r\ge b_j)$ within $\delta$. Form
$$T=\sum_j(b_j-b_{j-1})v_j^2.$$
With exact tails this equals the expected rounded minimum. Rounding loses at most the multiplicative factor $4/5$ after discarding at most $\delta$ below the first level. Tail errors lose at most $2\delta\sum_j(b_j-b_{j-1})\le\delta$, so
$$e\ge T\ge(4/5)(e-\delta)-\delta\ge(11/16)e\ge 1-\sqrt{1-e},$$
using $e\le1/2$ in the last step. This recovers the requested interval on the witness via scalar tail integrals only. The necessary distinction in I1.3 is how much mass different reliability scales carry jointly in the quadratic form. H alone cannot supply it. The oracle lower bound and this recovery agree in order for the hard inputs, without asserting uniqueness of the summaries.

## Attempt history

| Date and revision | Step taken | Outcome | First gap, loss or failure | What remains valid |
| --- | --- | --- | --- | --- |
| 2026-12-21, `ede2b48` | Bound each forward term by splitting orders at two | A constant-factor estimate sufficed for one exponent | Did not optimise the finite answer | Replaced by the simultaneous weighted AM-GM estimate in I1.1 |
| 2026-12-21, `ede2b48` | Match individual subexperiments | Equal moments of a latent survival probability suffice | A fixed arity does not cover general joint access | I1.2 and [I2](I2_obstruction_02.md) |
| 2026-12-21, `ede2b48` | Match arbitrary scalar integrals by sparse measures | Query lower bound at n = M = 2 | The scale also tends to zero exponentially in d | I1.3 and I1.4 |
| 2026-12-21, `193cfa1` | Consider a finite-precision lower bound at fixed nonzero scale by sparse matching | No such conclusion from this argument | Ratio uses $d/(k+2)$ while $\log(1/e)=\Theta(d)$ | Polynomial dependence on precision remains open in general |

## Tightness and cost

| Test | Full mixture compared with e | Obstructions and surviving possibilities |
| --- | --- | --- |
| Finite | F1 would give the entire interval | I1.2 and I1.3 preclude even a constant fraction from the specified summaries. I1.4 recovers the witness with more precision-dependent queries. |
| Error exponents | F1 implies equal lower and upper limits in both laws by a discrepancy at most $\log 2/n$ when positive and simultaneous zeros otherwise | Exponential failure for fixed arity, linear recovery by binary information in I1.2 |
| Success exponents | I1.1 gives exponential failure with the exact half factor. In linear growth lower and upper limits are zero for any valid lower bound. | Exponential failure for scalar B, all relaxations, and fixed arity. Linear agreement is automatic. |
| Reliable and strong sets | F1 would preserve both sets including boundaries for each growth law, by the two-sided comparison | I1.2 gives incompatible rate sets under both laws. Its positive exponential boundary is in neither set. |

The lower bounds charge scalar calls and allow unlimited computation and memory between them. All examples use arrays independent of gamma. There is no universal algorithm asserted in this record.

| Quantity | General n,M | Exponential | Linear |
| --- | --- | --- | --- |
| I1.1 witness evaluation | Given the reveal probability, one scalar equation in one unknown after computing $\rho=1-(1-p)^n$. The proof optimises over all weights and individual orders analytically. | $\log M\sim n\gamma$ | $\log M\sim\log n$ |
| I1.2 restricted oracle | $\sum_{j=1}^{\min(k,M)}\binom Mj=O(M^k)$ subexperiments for fixed k, each potentially infinite-dimensional. Even free access and unlimited optimisation fail. On the witness only k moments including normalisation are needed to specify these data. | $O(\exp(kn\gamma))$ subexperiments | $O(n^k)$ subexperiments |
| I1.3 scalar calls | $k+2\ge 3d/10$ at n = 2, any M. A bound depending only on n,M fails. | No inference at growing n | No inference at growing n |
| I1.4 witness recovery | $O(b)$ scalar queries with $O(b)$ bits each for $b=1+\lceil\log_2(1/L)\rceil$. Use rational levels and dyadic one-sided probabilities. Streaming exact products and sums take $O(b)$ bits of working memory and $O(b^3)$ bit operations by schoolbook arithmetic, apart from oracle costs. No optimisation. | Only a fixed n witness | Only a fixed n witness |

The exact scalar equalities in I1.1 need no numerical evaluation. To locate $\beta$ to accuracy $\Delta$ requires $O(1+\log(1/\Delta))$ bisection comparisons with exact sign access, giving $\Delta\log M$ uncertainty in $\log(1-B)$. Exponential test 3 on that array needs $o(n)$ log uncertainty, whereas fixed absolute error on B can conceal the entire success scale. Finite precision sign comparison is not assumed generally available. For I1.2 exact information suffices to prove a failure, independently of its cost. No global polynomial cost conclusion follows.

## Independent audit

Pending independent derivation, challenge and literature comparison. Context only, [Polyanskiy and Verdú, equations (34)–(35)](https://arxiv.org/pdf/1309.0141) reduce decisions to binary tests, and [Bruno, Vandenbroucque and Esposito, Theorem 1, equation (5)](https://arxiv.org/pdf/2601.09550) bound a binary test under mutual absolute continuity. The private-mass mixture in I1.1 is singular in the reverse direction, which is handled from the frozen definition. The atomless partition theorem above is prior work. No novelty claim or numerical evidence.

## Formal verification

| Claim ID | Exact Lean type | Revision, module and declaration | Command and tool versions | Log and exit status | Independent reviewer |
| --- | --- | --- | --- | --- | --- |
| I1.1–I1.4 | None yet. Assertions and refuted quantifiers given above. | No Lean declaration | Pending separate modules importing Statement and `bash scripts/verify.sh theorem MODULE DECLARATION` for each | No run | Pending |

## Outcome

The broad impossibility question remains open. Exact mixture preservation and relaxations already face an exponential success-exponent obstruction if I1.1 passes review. Stronger corrections and richer joint information survive. In particular the scalar integral argument leaves open parameterised families, precision-dependent algorithms, randomised approximation and alternative access to the laws. The next recovery step is [I2_obstruction_02](I2_obstruction_02.md). Independent audit and Lean formalisation of the finite mixture witness are pending.


### Correction after independent challenge, 2026-12-21

A1 identified that a signed lower endpoint could increase the squared tail sum. The recovery sketch now clips every lower endpoint at zero before squaring. Choose L as a power of two for exact m, or record an additional constant-factor loss with a certified shorter lower bound. These changes only concern the proposed recovery procedure. See [A1](A1_audit_01.md) for the attack.
