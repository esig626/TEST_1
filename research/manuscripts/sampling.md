# Sampling a minimax error bound from one-observation probabilities

## Abstract

For $M$ arbitrary laws and $n$ independent observations, we use probabilities of events defined by the **joint vector of densities on one observation**. A geometric grid turns these events into prefixes of a finite alphabet. We correct the prefix probabilities, weight words by pairwise likelihood overlap and sample the resulting vector using a convolution in two exponents. A multiplicative update uses the entire sampled vector. For a supplied positive lower bound on one off-diagonal overlap and any integer $K\ge1$, explicit tolerances and a fixed number of ideal draws yield a lower bound on minimax error except with probability at most $1/K$. On the same event one minus the reported bound lies between minimax success and three times that success probability. We give integer formulas for the gain and the running average, and a separate finite sampling result for rational masses. The confidence bound concerns one experiment with fixed replies.

## 1. Experiment and guarantee

Fix $n\ge1$ and $M\ge2$. The probability measures $R_1,\ldots,R_M$ on the same measurable space may coincide or be mutually singular. Under label $i$ the observations have law $R_i^{\otimes n}$. Write $r=e_n^\star$ for the [frozen minimax risk](../../Statement.lean#L29-L75), the infimum over measurable randomized rules of the largest error probability over labels. One common rule must serve every label, with nonnegative weights summing to one at every sample. Write $B$ for the [full mixture converse](../../Statement.lean#L88-L118). It uses the entire closed simplex for one common mixture of the product laws, with both divergence directions and all orders above one available separately for each label, including the conventions for infinite divergences.

Use the mean law $\mu=M^{-1}\sum_iR_i$ and densities $f_i=dR_i/d\mu$. Define the single-observation overlaps

$$
a_{ij}=\int\min(f_i,f_j)\,d\mu .
$$

The mean law dominates every component. It serves as an integration measure and places no prior on the unknown label.

Call an output $y$ **approved** if there exists a Fourier score $t$ of an experiment with the same $n,M,r,B$ and some dominating probability such that $y\le t$ and $t-y\le r/(4M)$. This is the [existential condition](../../Statement/ScorePrecision.lean#L12-L13) used in [the Fourier comparison](fourier.md). Call $y$ **good** if it is approved and

$$
1-\sqrt{1-r}\le y\le r,\qquad 1-y\le3(1-r).
\tag{1}
$$

The event describes properties of the output. It supplies no observable test of whether a realized run succeeded.

### Theorem 1. One experiment with fixed replies

If all $a_{ij}$ with $i\ne j$ vanish, $r=0$ and returning zero is good. Otherwise take $i\ne j$ and an integer $b\ge0$ with $a_{ij}\ge2^{-b}$. The zero case or the positive lower bound is an input to the prescription.

For $m\ge1$ put $\ell(m)=1+\lfloor\log_2 m\rfloor$, with $\ell(0)=1$. For any integer $K\ge1$, use

$$
\begin{aligned}
Q&=440M^3,& \eta&=1/Q,& J&=nQ,& \beta&=J/(J+1),\\
u&=\ell(Q)+(n+2)\ell(M)+bn,& d&=Ju,& C&=(d+2)^M,\\
s&=\ell(6n)+M\ell(d+2)+u,& \delta&=2^{-s},&
N&=M^2Q^3+2KQ^2 .
\end{aligned}
\tag{2}
$$

For every ordered pair fix an ordering of the $C$ joint density codes and a function of the prefix index giving the probabilities in §2 within absolute error $\delta$, with exact endpoints. The functions must be fixed independently of the draws. They may differ between pairs and need not be monotone. The ideal theorem allows real replies.

Form the finite proposal in §§2–3 with mass $A'$. Use $N$ fresh independent draws from its normalized law, the update in §4 and the rounded gains of §5. For the average $\bar m$ of the observed costs, return

$$
y=\max\{0,A'\bar m-44\eta A'\}.
\tag{3}
$$

Then $N>0$, $A'>0$, the sum of the pair weights is $A'$, and

$$
\Pr\{y\text{ fails to be good}\}\le 1/K .
\tag{4}
$$

At $K=1$ this probability bound is vacuous. The randomness concerns evaluation of a bound for the given laws. The $N$ draws are auxiliary to the testing problem with $n$ observations.

**Proof plan.** We first compare unnormalized expectations, even when different orderings give different approximations. We then identify the finite probability law required by the [online optimizer](optimizer.md). Sections 4–6 prove the general error bound, the gain approximation and the choice (2). Section 7 treats discrete sampling separately.

## 2. One observation and a finite proposal

Let $p=M+2$. For $z\ge0$ coordinatewise and $w$ in the closed probability simplex $\Delta_M$, define

$$
H(z)=\sum_{i<j}\min(z_i,z_j),\qquad
G_w(z)=w\cdot z-\|(w_i z_i)_i\|_p,\qquad
h_w(z)=G_w(z)/H(z),
$$

with $h_w=0$ when $H=0$. Under $\mu^{\otimes n}$ put $x_i=\prod_{\ell=1}^n f_i(X_\ell)$ and

$$
A=\mathbb E H(x),\qquad T_w=\mathbb E G_w(x)=1-\mathbb E\|(w_i x_i)_i\|_p,\qquad
T=\sup_w T_w.
$$

These product means serve the proof. The target $T$ equals the [single-observation Fourier score](fourier.md#theorem-1-finite-comparisons). By [the overlap comparison](optimizer.md#theorem-1-an-overlap-scale-for-the-power-deficit),

$$
0\le h_w\le1,\qquad Hh_w=G_w,\qquad
0\le T_w\le r\le A\le M(M-1)r .
\tag{5}
$$

Indeed the norm lies between the sum and any one coordinate. Keeping the coordinate with largest **unweighted** $z_i$ bounds the deficit by $\sum_{j\ne i}w_j z_j\le H(z)$. Domination gives $\mathbb E x_i=1$. The upper bound $T_w\le r$ follows from the attained dual representation. A rule selecting a largest likelihood has worst error at most $A$. Conversely the error probabilities of any common rule under labels $i,j$ sum to at least their sample overlap. Summing this last inequality over unordered pairs and taking the infimum gives the upper bound on $A$.

### Lemma 2. Encoding and prefix correction

For now take any integer $d\ge0$, $0\le\beta\le1$ and $\delta\ge0$. A scalar density receives digit $k+1$ for the **first** $0\le k\le d$ with $M\beta^k$ at most the density. If none qualifies the digit is zero. The decoded values are $M\beta^k$ and zero respectively. Ties are included, and $\beta^0=1$ even at $\beta=0$.

For each ordered pair $\lambda$ take any bijection from slots $0,\ldots,C-1$ onto the $M$-tuples of digits, where $C=(d+2)^M$. Let $g_\lambda$ be the slot of the digit vector on one observation. Its law $q^\lambda$ under $\mu$ has prefix

$$
F_\lambda(h)=\sum_{a<h}q^\lambda_a=\mu\{X:g_\lambda(X)<h\},\qquad 0\le h\le C .
$$

The integration predicates may involve **all** $M$ densities, including exact threshold decisions. Write $z^\lambda(\mathbf a)$ for the vector obtained by multiplying decoded values coordinatewise along a word $\mathbf a$ of $n$ slots. Each word gives a vector in $[0,M^n]^M$, including words of probability zero. Write $\tilde x$ for the vector of products after rounding the original densities by this grid.

For any real test $\varphi$ on vectors,

$$
\mathbb E_{(q^\lambda)^{\otimes n}}\varphi(z^\lambda)
=\mathbb E_{\mu^{\otimes n}}\varphi(\tilde x)=:I(\varphi).
\tag{6}
$$

Fix replies $a_\lambda(j)$ with $a_\lambda(0)=0$, $a_\lambda(C)=1$ and $|a_\lambda(j)-F_\lambda(j)|\le\delta$ for every $0\le j\le C$. Suppress $\lambda$ and set

$$
E(j)=\frac{a(j)+2j\delta}{1+2C\delta},\qquad v_i=E(i+1)-E(i).
\tag{7}
$$

Then $v$ is a probability vector and

$$
\sum_i|v_i-q_i|\le6C\delta,\qquad
|\mathbb E_{v^{\otimes n}}\varphi(z^\lambda)-I(\varphi)|\le6nC\delta L
\tag{8}
$$

whenever $|\varphi|\le L$ throughout the box and $L\ge0$.

**Proof.** Every threshold event is measurable and there are finitely many digits. Each word has a rectangular preimage of product mass $\prod_\ell q^\lambda_{a_\ell}$. Decoding agrees pointwise with the grid. Summing over the partition gives (6) without requiring measurability of $\varphi$ away from this finite range.

Write $e_j=a(j)-F(j)$. The numerator of $v_i$ is $q_i+2\delta+e_{i+1}-e_i$, between $q_i$ and $q_i+4\delta$. The endpoints make the sum one. Thus $|v_i-q_i|\le4\delta+2C\delta q_i$, which sums to the first bound in (8). Replacing one letter law at a time changes any word mean of a test bounded by $L$ by at most $L\sum_i|v_i-q_i|$ per replacement. Apply (6). The shift in (7) also applies to slots of zero true mass. We use the overlap hypothesis in Theorem 1 to distinguish the cases before making this correction.

### Lemma 3. Uniform error before normalization

Let $\tau_{ij}(z)=\min(z_i,z_j)/2$ for $i\ne j$ and $\tau_{ii}=0$. With $v^\lambda$ from (7), define

$$
P(\varphi)=\sum_\lambda
\mathbb E_{(v^\lambda)^{\otimes n}}
 [\tau_\lambda(z^\lambda)\varphi(z^\lambda)],\qquad
 A'=P(1),\qquad V_w=P(h_w).
\tag{9}
$$

The formal input includes diagonal pairs. Their terms vanish identically, so the true prefix may be used there as a formal choice without making any queries. Put

$$
Y=I(H),\qquad Z_w=I(G_w),\qquad
R=6nCM^{n+2}\delta,\qquad D=M^n\beta^d .
$$

For all weights simultaneously,

$$
\begin{aligned}
|A'-Y|&\le R,& |V_w-Z_w|&\le R,\\
Y&\le A,& \beta^n A&\le Y+M^2D,\\
Z_w&\le T_w,& \beta^n T_w&\le Z_w+D .
\end{aligned}
\tag{10}
$$

In particular, suppose

$$
A>0,\quad 0<\eta\le1,\quad 440 M^3\eta\le1,\quad
1-\eta\le\beta^n,\quad R\le\eta A,\quad M^2D\le\eta A .
\tag{11}
$$

Then $A/2\le A'\le2A$ and $|V_w-T_w|\le10\eta A$ for every $w$.

**Proof.** For $0\le\varphi\le1$ on the box, apply (8) to each $\tau_\lambda\varphi$ with $L=M^n$. All $M^2$ reference terms have the same functional $I$, and their sum is $I(H\varphi)$. This gives $|P(\varphi)-I(H\varphi)|\le R$. Take $\varphi=1,h_w$ and use (5). No comparison of the two conditional laws for opposite orientations is needed.

The last two rows are [the common grid inequalities](optimizer.md#theorem-4-rounding-densities-before-multiplication). Indeed $f_i\le M$ almost everywhere. Each retained factor is at least $\beta$ times its original value, while one discarded factor gives $x_i\le D$. Hence $0\le\tilde x_i\le x_i$ and $\beta^n x_i\le\tilde x_i+D$. Applying the minimum comparison costs at most $M^2D$ in the sum. For the deficit the supporting vector of the norm at $w\tilde x$ leaves coefficients between zero and $w_i$, costing at most $D$. This argument integrates the whole rounded deficit, since rounded coordinates need not have mean one.

Under (11), $1-\beta^n\le\eta$, $T_w\le A$ and $\eta\le1/8$. Thus $A'\ge(1-\eta)A-M^2D-R\ge A/2$ and $A'\le A+R\le2A$. Likewise $T_w-V_w\le(1-\beta^n)T_w+D+R$ and $V_w-T_w\le R$, giving the stated tolerance with slack.

## 3. Sampling the proposal by two exponent sums

### Lemma 4. Pair law and pooled law

Fix an ordered pair $(i,j)$ with $i\ne j$. For this pair suppress the superscript on $v$ and $z$. Discard a letter in the convolution if digit $i$ or $j$ is zero. Otherwise its pair of digits is $(k_1+1,k_2+1)$, with $k\in\{0,\ldots,d\}^2$. Let $m_k$ be the sum of $v_a$ over letters of this code. These masses can sum to less than one. Leave them unnormalized so the recurrence accounts for discarded letters.

There exists an ordering with the two selected digits first. For $L=(d+2)^{M-2}$, the code $k$ occupies the half-open interval $[l,l+L)$ with

$$
l=L\big((d+2)(k_1+1)+k_2+1\big).
$$

Indeed the other digits run through the $L$ possible suffixes. In this order $m_k=E(l+L)-E(l)$, and when $m_k>0$ the conditional probability of a slot below $j'$ in that block is $(E(j')-E(l))/m_k$ for $l\le j'\le l+L$. Both formulas telescope (7). The following sampling identity permits any ordering.

Start $D_0$ with unit mass at $(0,0)$ and zero elsewhere, and form

$$
D_{t+1}(s)=\sum_k m_k D_t(s-k).
\tag{12}
$$

A negative predecessor coordinate gives a zero term. The support at time $t$ lies in $\{0,\ldots,td\}^2$. There are $(d+1)^2$ possible increments, $(nd+1)^2$ terminal slots and $(n+1)(nd+1)^2$ slots in the padded table. For this pair put

$$
U(s)=D_n(s)M^n\min(\beta^{s_1},\beta^{s_2}),\qquad
W_{ij}=\sum_s U(s).
$$

When $W_{ij}>0$, choose the terminal state with probabilities $U(s)/W_{ij}$. From a state $s$ at time $t+1$ choose $k$ and then a letter $a$ of code $k$ with respective probabilities

$$
\frac{m_k D_t(s-k)}{D_{t+1}(s)},\qquad \frac{v_a}{m_k}.
$$

Use that letter as the first of the remaining word and continue from $s-k$. Decode the **full** word into the vector $z$. Then

$$
W_{ij}=\mathbb E_{v^{\otimes n}}\min(z_i,z_j),\qquad
W_{ij}\mathbb E_{\rm draw}[\varphi(z)]
=\mathbb E_{v^{\otimes n}}[\min(z_i,z_j)\varphi(z)] .
\tag{13}
$$

For zero total the unnormalized terms vanish and no draw is required.

Give the pair weight $W_{ij}/2$ and diagonal pairs weight zero. Their sum is $A'$. If $A'>0$, choosing the pair proportionally to these weights and drawing its vector gives mean $P(\varphi)/A'$ for every real test.

**Proof.** Induct on (12) for the support. At a positive state the transition probabilities sum to one by (12), and a positive transition has positive $m_k$ and positive predecessor mass. The second choice is then a probability on the correct code.

For any word test $\psi$, multiplying the mean of the backward procedure from $s$ by $D_t(s)$ gives the $v^{\otimes t}$ mean of $\psi$ restricted to words with no discards and exponent sum $s$. At $t=0$ only the empty word contributes. For the induction step, multiplication by $D_{t+1}(s)$ cancels the transition denominator, and the letter choice cancels $m_k$, leaving $v_a D_t(s-k)$ for each eligible letter. At zero denominators every corresponding nonnegative mass is zero, so the unnormalized identity still holds. Applying induction to the suffix proves the assertion for position-dependent tests as well.

On a retained word the two products are $M^n\beta^{s_1}$ and $M^n\beta^{s_2}$. A discarded word has minimum zero. Multiply the identity by the terminal tilt and sum over $s$, first with test one and then with the desired test. This proves (13), with $0^0=1$ for the zero exponent. Summing half the unnormalized identities gives (9), since both orientations use their own law. Only now divide by $A'$.

## 4. Optimization and the good event

### Lemma 5. General probability bound

Assume (11) and keep the fixed prefix functions. Let

$$
F(w)=V_w/A',\quad P_{\max}=\sup_{w\in\Delta_M}F(w),\quad
u_i(w)=(1-\eta)w_i+\eta/M,\quad \alpha=\eta^2/M .
$$

For a simplex point $v$ and vector $z\ge0$, write $x=vz$ for componentwise multiplication. Define

$$
d_i(x)=(x_i/\|x\|_p)^{p-1},\quad
q_i(v,z)=z_i(1-d_i(x))/H(z),\quad
(\mathcal L_\eta q)_i=(1-\eta)q_i+\frac{\eta}{M}\sum_j q_j .
$$

Use $d_i(0)=0$ and $q_i=0$ at $H=0$. The exact gain is $g(w,z)=\mathcal L_\eta q(u(w),z)$. Fix a gain function $\widehat g(w,z)$ nonnegative for every weight and every real vector, satisfying for all $w$ and $z\ge0$

$$
\widehat g_i(w,z)\le M/\eta,\qquad |\widehat g_i(w,z)-g_i(w,z)|\le\eta .
\tag{14}
$$

Take $N\ge1$ with $\log M\le N\alpha\eta$. Start at $w_{0i}=1/M$. At each $0\le t<N$ use a fresh draw $z_t$ from Lemma 4, independent of the past, and set

$$
b_t=\widehat g(w_t,z_t),\quad m_t=w_t\cdot b_t,\quad
w_{t+1,i}=\frac{w_{ti}(1+\alpha b_{ti})}{1+\alpha m_t},\qquad
\bar m=N^{-1}\sum_{t<N}m_t .
\tag{15}
$$

Then the probability that (3) fails to be good is at most $2/(N\eta^2)$.

**Proof.** Consider the auxiliary finite distribution on all pairs and words with masses

$$
\frac{1}{A'}\left(\prod_{\ell=1}^n v^\lambda_{a_\ell}\right)
\tau_\lambda(z^\lambda(\mathbf a)).
$$

Its objective is $F$, with $0\le F\le1$. By Lemma 4 the sampled and auxiliary distributions agree on every test of the vector. Both the cost and next weight use only that vector and the current weight. Thus the one-step identity applies to the continuation for any remaining number of steps, including when distinct atoms have the same vector. The formal recursion starts at total zero, adds $m_t$ before the next step and ends with the indicator of failure evaluated at the total divided by $N$.

Apply [the fresh-draw estimate](optimizer.md#theorem-3-one-fresh-draw-per-update) to this finite distribution. It gives

$$
\Pr\{\bar m\notin[P_{\max}-6\eta,P_{\max}+2\eta]\}\le\frac{2}{N\eta^2}.
\tag{16}
$$

For clarity, fix $v$ with $F(v)>P_{\max}-\eta$ before sampling. For the potential $V_t=\alpha^{-1}\sum_i v_i\log w_{ti}$, the supporting gain and product update give

$$
h_v(z_t)-3\eta+V_t-V_{t+1}\le m_t\le h_{u(w_t)}(z_t)+\eta .
$$

The lower estimate uses $(1-\eta)x\le\log(1+x)\le x$ on $[0,\eta]$, (14) and the smoothing loss. Here $V_0=-\log M/\alpha$ and $V_N\le0$. Center the two scores at $F(v)$ and $F(u(w_t))$ given the past. Each sum of centered scores has second moment at most $N$ by conditional centering and the unit bound. Leaving the displayed closed interval forces a deviation beyond $N\eta$ in one of the two sums, which proves (16).

By Lemma 3, $|A'F(w)-T_w|\le10\eta A$ uniformly. Taking suprema on both sides of the two inequalities gives $|A'P_{\max}-T|\le10\eta A$ without requiring a maximizer. Throughout the interval in (16),

$$
|A'\bar m-T|\le 6\eta A'+10\eta A\le22\eta A.
$$

Apply [the deterministic tolerance result](optimizer.md#theorem-1-an-overlap-scale-for-the-power-deficit) with error parameter $22\eta$. Indeed $20M^3(22\eta)\le1$. Subtracting $44\eta A'$ covers the overestimate since $A'\ge A/2$. Clipping at zero leaves a lower endpoint, and the loss on this interval is bounded by

$$
0\le T-y\le110\eta A\le r/(4M),
$$

using $A\le M^2 r$. Thus the given experiment witnesses approval on the interval. The Fourier margin then gives (1). The terminal indicator of failure is bounded by the interval failure indicator, so averaging over the draws proves the claim. The exported good event itself uses an existential witness. The comparison with this particular $T$ above is the proof on the sufficient interval.

## 5. Rational gains and exact averaging

### Lemma 6. The rounded gain

For this calculation $M,Q$ may be any positive integers. Set $\eta=1/Q$. On $z\ge0$, for each $i$ choose the greatest integer $k_i\in[0,MQ^2]$ with $k_i/Q\le q_i(u(w),z)$. On other inputs the formal definition uses [Power.gain](../../Statement/PowerSupport.lean#L60-L62) as the threshold, with tick zero as the default if the set is empty. Only the sign of the output matters on those inputs. Define

$$
\widehat g(w,z)=\mathcal L_\eta (k/Q).
\tag{17}
$$

This map is nonnegative everywhere and satisfies (14) for $z\ge0$. In fact $\widehat g_i(w,z)\le g_i(w,z)$ there.

**Proof.** For nonnegative inputs the raw coefficients $q_i$ are nonnegative, and $u(w)\cdot q(u(w),z)=h_{u(w)}(z)\le1$. Each $u_i(w)\ge\eta/M$, so $q_i\le MQ$. Rounding down up to the stated cap loses at most $1/Q$ per coordinate. The linear map $\mathcal L_\eta$ preserves coordinatewise order and constant vectors. This gives the claim, including the global sign from the nonnegative ticks.

### Lemma 7. Integer comparisons and sizes

Keep the positive integer parameters of Lemma 6. For any $v\in\Delta_M$, $z\ge0$ and real threshold $t$, testing $t\le q_i(v,z)$ at $H=0$ amounts to testing $t\le0$. Otherwise put $x=vz$, $S_x=\sum_j x_j^p$, $c=z_i-tH(z)$. The test is equivalent to

$$
c\ge0,\qquad z_i^p x_i^{p(p-1)}\le c^p S_x^{p-1}.
\tag{18}
$$

For positive $S_x$, compare $z_i d_i(x)$ to $c$ and raise nonnegative quantities to the $p$th power. For $S_x=0$ both powered products vanish, leaving the sign condition.

Suppose $w_i=a_i/D_0$ and $z_i=b_i'/E_0$ with natural numerators and positive integer denominators. For a tick $k$ define

$$
\begin{aligned}
X_i&=(M(Q-1)a_i+D_0)b_i',&
Y_0&=\sum_{i\ne j}\min(b_i',b_j'),\\
A_i&=2Qb_i',& B_k&=kY_0,& S_X&=\sum_j X_j^p .
\end{aligned}
$$

The sum for $Y_0$ runs over ordered pairs. At $Y_0=0$ accept exactly $k=0$. Otherwise accept if and only if

$$
B_k\le A_i,\qquad
A_i^p X_i^{p(p-1)}\le(A_i-B_k)^p S_X^{p-1}.
\tag{19}
$$

Indeed $X_i=MQD_0E_0\,u_i(w)z_i$ and $Y_0=2E_0 H(z)$. In (18) take $v=u(w)$ and $t=k/Q$, scale $z_i$ and $c$ by $2QE_0$ and cancel the common powers. The sign test remains essential.

Starting at zero, try setting each of the $h=\ell(MQ^2)$ binary digits in descending order, keeping the change when accepted. The trace has $h$ trials, all at $k<2^h$, and returns $k_i$. Indeed the acceptance test is precisely $k\le k_i$, so with $j$ digits remaining the target lies between the current integer and that integer plus $2^j$ exclusive at the top.

For an integer $V\ge\max(2,M,Q,D_0,\max_j b_j')$, every trial satisfies

$$
X_i\le V^4,\qquad Y_0,A_i\le V^3,\qquad B_k\le V^7,\qquad S_X\le V^{4p+1}.
$$

Both products in (19) are at most $V^{4p^2}$, with natural subtraction truncated at zero when the sign test fails. The bounds use $a_i\le D_0$, $M(Q-1)+1\le MQ$, $k<2MQ^2$ and at most $M^2$ terms in $Y_0$. For the right product the exponent bound is $3p+(4p+1)(p-1)=4p^2-1$.

The rounded gain, its cost and the integer update have the following exact representations

$$
\begin{aligned}
C_i&=M(Q-1)k_i+\sum_j k_j,&
\widehat g(w,z)_i&=\frac{C_i}{MQ^2},\\
m&=\frac{\sum_i a_i C_i}{D_0 M Q^2},&
a_i^{\rm new}&=a_i(M^2 Q^4+C_i).
\end{aligned}
\tag{20}
$$

The first line expands (17). The last factor is proportional to $1+\alpha \widehat g(w,z)_i$, so normalizing the updated integers gives (15). Since $C_i\le M^2Q^3$, the sum of the integer weights grows by at most a factor $K_0=2M^2Q^4$ at a step. Starting from all ones, its value at time $t$ lies in $(0,M K_0^t]$.

For any sequence of represented nonnegative vectors, allow the input denominator $E_0$ to vary with the step. Denote the stage fraction in (20) by $c_t/d_t$. Starting at $(U_0,V_0)=(0,1)$, use

$$
(U_{t+1},V_{t+1})=(U_td_t+V_tc_t,V_td_t).
$$

Induction gives the accumulated sum, hence the mean for $N>0$ is exactly $U_N/(NV_N)$. The bound $d_t\le K_0^{t+1}$ gives $0<NV_N\le N K_0^{N^2}$, and $U_N\le NV_N M Q$ by the gain cap. If $K_0\le 2^L$ for a natural $L$, both integers are strictly below $2^{L(N^2+N+1)+1}$ since $N\le K_0^N$ and $MQ\le K_0$. These size statements concern the specified integer expressions and the average, conditional on the rational inputs.

## 6. Proof of Theorem 1 and growth substitutions

The [one-observation overlap criterion](certificates.md) gives $r=0$ when all off-diagonal overlaps vanish. Then (5) gives $A=T=0$, and the given experiment witnesses approval of zero. This also proves the zero conclusion whenever $A=0$.

For the positive case, the product of the $n$ single-observation minima for the witnessing pair is bounded above by the minimum of the products. Integration gives $A\ge a_{ij}^n\ge2^{-bn}$, counting the two orientations with weight one half. No product-space query enters (2).

For every natural $m$, $m\le2^{\ell(m)}$ and $\ell(m)\le m+1$. By (2) and the grid power bounds of [the optimizer theorem](optimizer.md#theorem-4-rounding-densities-before-multiplication),

$$
\begin{aligned}
\beta^n&\ge 1-n/J=1-\eta,& \beta^d&\le2^{-u},\\
2^u&\ge QM^{n+2}2^{bn},& 2^s&\ge6nC\,2^u .
\end{aligned}
$$

Consequently $M^{n+2}\beta^d\le\eta A$ and $6nCM^{n+2}2^{-s}\le\eta A$. This proves (11). Lemmas 3 and 4 give the positive mass and pair identity. Lemma 6 supplies (14). Since $N\ge M^2Q^3$ and $N\ge2KQ^2$,

$$
N\eta^3/M\ge M\ge\log M,\qquad 2/(N\eta^2)\le1/K .
$$

Lemma 5 proves (4).

### Exact dependence on the growth law

Fix one arbitrary array of experiments indexed by valid $(n,M)$ before varying $\gamma>0$. Put $m_E=\lceil e^{n\gamma}\rceil$ and $m_L=\lceil n\gamma\rceil$. Skip cells with $m_L<2$. For $x=E,L$ let $b_x,K_x$ denote the supplied integers whenever $(n,m_x)$ has a positive off-diagonal overlap. For concise substitutions put

$$
Q_x=440m_x^3,\quad u_x=\ell(Q_x)+(n+2)\ell(m_x)+nb_x,\quad
d_x=nQ_x u_x,\quad s_x=\ell(6n)+m_x\ell(d_x+2)+u_x .
$$

The following are the same formulas (2), (12), (15) and (19) evaluated on the two grids.

| Quantity | Exponential | Linear |
| --- | --- | --- |
| Depth | $440n m_E^3 u_E$ | $440n m_L^3 u_L$ |
| Slots and absolute prefix tolerance | $(d_E+2)^{m_E}$ and $2^{-s_E}$ | $(d_L+2)^{m_L}$ and $2^{-s_L}$ |
| Increments and padded table slots per pair | $(d_E+1)^2$ and $(n+1)(nd_E+1)^2$ | $(d_L+1)^2$ and $(n+1)(nd_L+1)^2$ |
| Simplex variables and sign constraints | $m_E$ each, one normalization | $m_L$ each, one normalization |
| Gain trials per coordinate | $\ell(m_E Q_E^2)$ | $\ell(m_L Q_L^2)$ |
| Ideal draws | $440^3 m_E^{11}+2K_E\,440^2 m_E^6$ | $440^3 m_L^{11}+2K_L\,440^2 m_L^6$ |

In particular the powers of the label count in the horizon become powers of $\lceil e^{n\gamma}\rceil$ on the first grid and of $\lceil n\gamma\rceil$ on the second. Neither $b_x$ nor $K_x$ is eliminated by substitution. The law of (9) is specified on $M^2 C^n$ pair and word indices. A grouped mass in the indicated order uses two corrected endpoints, and an internal prefix of a positive block uses one further endpoint given those two. The table sizes grow with $n$ even at fixed $M$. The bounded analytical expression is the Fourier formula in [W4](fourier.md). These identities give no total runtime or memory bound for preparing or sampling the law. They leave the cost of supplying the overlap information, the ordering, density comparisons and certified one-observation integrals external.

## 7. A separate primitive for rational probabilities

### Lemma 8. Prefix lookup, rejection and adaptive draws

Let $c$ nonnegative rational masses have positive sum. For any positive integer divisible by their reduced denominators, multiplying the masses by it gives nonnegative integer weights $w_i$ with the same normalized probabilities. The product of the denominators is one such integer. This existence assertion gives no efficient way of acquiring it for a large implicit alphabet.

Take a fixed exact integer prefix function $P_0$ with $P_0(0)=0$, $P_0(i+1)=P_0(i)+w_i$ for $0\le i<c$, and total $T_0=P_0(c)>0$. For an integer threshold $0\le t<T_0$ the lookup returns a positive-weight index with

$$
P_0(i)\le t<P_0(i+1)
$$

using at most $\lceil\log_2 c\rceil$ interior probes. Start with $[l,r)=[0,c)$ and at midpoint $j=\lfloor(l+r)/2\rfloor$ retain the left half if $t<P_0(j)$, the right half otherwise. The bracket persists and after each probe the new width is at most the ceiling of half the old width. Stop at a singleton. Each index occurs on exactly $w_i$ thresholds, including zero occurrences on flat portions.

Let $T_0\le2^j\le2T_0$, for example $j=\lceil\log_2 T_0\rceil$. On a tape of $R_0\ge0$ independent uniform $j$-bit blocks, take the first integer below $T_0$, then look it up. If all blocks fail, return a flag. At most $R_0$ block tests, $R_0 j$ bits and $\lceil\log_2 c\rceil$ interior probes are used, with no interior probes on failure. Write $a=2^j-T_0$. Among the $2^{R_0j}$ tapes, $a^{R_0}$ give the flag and $w_i m_{R_0}$ give index $i$, where

$$
m_0=0,\qquad m_{r+1}=2^{rj}+a m_r .
$$

Indeed a fixed acceptable threshold may occur immediately, leaving any suffix, or after any of the $a$ rejected first blocks. The flag probability is at most $2^{-R_0}$, and for $R_0>0$ the conditional output given acceptance has probabilities $w_i/T_0$. With zero attempts only the flag occurs. If $T_0=1$, the minimal width is zero.

Consider a finitely branching tree of depth at most $H_0$. Conditional on reaching a given internal node, let $u_i$ be the ideal branch probabilities and $v_i$ the successful branch masses before any renormalization for the flag. Assume $0\le v_i\le u_i$ and $1-\sum_i v_i\le\rho$, where $\rho\ge0$. The preceding draw has this property with $\rho=2^{-R_0}$. Choices and subsequent trees may depend on the path. For a leaf test valued in $[0,1]$, count every flag as zero. The ideal and capped means $I,V$ satisfy

$$
0\le V\le I\le1,\qquad I-V\le H_0\rho .
$$

Induct on depth. For child values $I_i,V_i$, the difference is $\sum_i(u_i-v_i)V_i+\sum_i u_i(I_i-V_i)$. The first term is at most $\rho$ and the second at most $(H_0-1)\rho$ at a branching node. This argument keeps the omitted mass at every step. It makes no assertion that conditioning a complete adaptive run on success recovers the ideal law.

The rational and integer hypotheses here are separate from the real reply hypothesis of Theorem 1. For dyadic replies $a(j)=A_j2^{-s}$ with integer $0\le A_j\le 2^s$, [the corrected endpoint](../../Statement/CountsPrefix.lean#L25-L32) in (7) takes the form $(A_j+2j)/(2^s+2C)$, so one should allow rational probabilities. The verified ideal bound (4) does not include flags. The [companion work on finite tapes](../attempts/W12_tapepaper_01.md) treats the further composition and the probability space across experiments.

## 8. Statistical implications and limits of the guarantee

On any good outcome, (1) implies $0\le y\le r\le1-(1-y)^2$. The full mixture $B$ satisfies the same square-root comparison by [the mixture theorem](mixture.md). Applying the interval once to each bound gives $1-\sqrt{1-B}\le y\le1-(1-B)^2$. For $0<\varepsilon<1$, inversion gives the following implications on that outcome.

| Sufficient | Target | Necessary |
| --- | --- | --- |
| $y\le1-\sqrt{1-\varepsilon}$ | $r\le\varepsilon$ | $y\le\varepsilon$ |
| $y\ge1-\varepsilon$ | $r\ge1-\varepsilon$ | $y\ge1-\sqrt{\varepsilon}$ |

Each row follows by applying the interval for $r$ to the target. These are pointwise implications at fixed $n,M$ and hence at each admissible size on either grid where the output is good. They require no monotonicity in $n$ and leave a gap between the two tests.

For a fixed array of outcomes, assume approval eventually along the path being considered. On each growth grid the lower and upper limits of $-n^{-1}\log y$ agree with those for $r$, and those of $-n^{-1}\log(1-y)$ agree with those for $1-r$, with $-\log0=+\infty$. Indeed $r/2\le y\le r$ preserves exact zeros and $1-r\le1-y\le3(1-r)$ controls success. Multiplicative constants contribute vanishing logarithmic errors. The limits to zero and to one are each equivalent for $y$ and $r$. If the eventual hypothesis holds for every positive rate, both sets of rates therefore agree including all boundary memberships, separately on each grid. The mixture itself preserves the error exponents and endpoint sets. Its success exponent can lose a factor of two on exponential paths. On linear paths both success exponents vanish by the uniform guessing floor, as detailed in [the scalar mixture comparison](mixture-gap.md).

Theorem 1 gives a probability bound in each fixed cell. The eventual or simultaneous hypotheses in these implications require their own probability argument.

## Formal record

The proof source is [MinimaxTesting.computation](../../Statement/Computation.lean#L87-L98) at `4639118`, specifically [SamplingClaims](../../Statement/ComputationBase.lean#L17-L116) and [ArithmeticClaims](../../Statement/ComputationBase.lean#L118-L140), supplied by [sampling](../../Statement/Sampling.lean#L14) and [arithmetic](../../Statement/Arithmetic.lean#L16). The endpoint identity connecting §7 to the companion work is [Counts.numerator_eq in Counts.Guarantees](../../Statement/CountsResult.lean#L13-L25). The [joint replay](../logs/computation-4639118.log) covers these conjuncts and their dependencies. Names in the table have prefix `MinimaxTesting`. Results inside the proofs are distinguished from the final good-event predicate in §4.

| Part | Source declarations at `4639118` |
| --- | --- |
| Theorem 1 and §6 | [Experiment.meanLaw_spec](../../Statement/CertificateMean.lean#L70), [Experiment.letterOverlap_pow_le_sample and risk_zero_iff_letterOverlap_zero](../../Statement/CertificateOverlap.lean#L60), [Prefix.good](../../Statement/SamplingRisk.lean#L13), [Prefix.zero_mass and sampler](../../Statement/PairSampler.lean#L13), [Prefix.scale_lower, no_pair and steps_bound](../../Statement/SamplingScale.lean#L13), [Prefix.width_bounds, level_bits, answer_bits and grid_bits](../../Statement/SamplingBits.lean#L13), [Prefix.granularity, depth, base, tolerance and budget](../../Statement/SamplingBudget.lean#L13) |
| Lemma 2 | [Prefix.digit, level_digit and Code](../../Statement/PushforwardGrid.lean#L27), [Prefix.pushforward](../../Statement/Pushforward.lean#L109), [Prefix.close, mass_bounds, law and law_error](../../Statement/PrefixLaw.lean#L29), [Prefix.perturb and prefix_error](../../Statement/PrefixProduct.lean) |
| Lemma 3 | [Prefix.tilt_sum and Prefix.Proposal.evaluate_error](../../Statement/PairEstimate.lean#L16), [Prefix.approx, per_pair_control and pair_control](../../Statement/RoundedProposal.lean#L17), [Prefix.compare_error and proposal_error](../../Statement/ProposalError.lean#L12) |
| Lemma 4, intervals and states | [Convolution.represents, ordered and exists_ordered](../../Statement/ConvolutionPair.lean#L27), [Convolution.interval_queries](../../Statement/ConvolutionPrefix.lean#L51), [Convolution.sizes, outside, transition_law and within_law](../../Statement/Convolution.lean#L23) |
| Lemma 4, sampling identity | [Convolution.backward_mass](../../Statement/ConvolutionBackward.lean#L91), [Convolution.choose_law, total_eq and sample_eq](../../Statement/ConvolutionTilt.lean#L83), [Convolution.restore, pooled, pooled_mass and pooled_law](../../Statement/ConvolutionProposal.lean#L16), [Convolution.convolution](../../Statement/ConvolutionResult.lean#L10) |
| Lemma 5 | [Prefix.Proposal.Atom, expectation and normalized_value](../../Statement/ProposalLaw.lean#L10), [Prefix.run, run_bound and drawPair_law](../../Statement/RepeatedSampling.lean#L16), [optimized_difference and Experiment.online_approved](../../Statement/OnlineTransfer.lean#L12), [Experiment.proposal_approved](../../Statement/ProposalPrecision.lean#L17), [Prefix.online_risk](../../Statement/SamplingRisk.lean#L18) |
| Lemmas 6–7 | [MW.rationalGain and GainGuarantees](../../Statement/GainGuarantees.lean#L11), [Power.gain_test and MW.raw_bounds](../../Statement/GainTest.lean#L53), [MW.tick_bounds and roundGain_bounds](../../Statement/GainRound.lean#L19), [MW.GainInt.accepts_iff, ticks_eq and numerator_eq](../../Statement/GainInteger.lean#L58), [MW.GainInt.transition and trajectory](../../Statement/GainTransition.lean#L35), [MW.GainInt.sizes and traced_spec](../../Statement/GainSize.lean#L82), [MW.averageGain and AverageGuarantees](../../Statement/GainAverage.lean#L116) |
| Lemma 8 | [Random.guarantees and Guarantees](../../Statement/RandomResult.lean#L10), [Random.common_scale and rational](../../Statement/RandomRational.lean#L23), [Random.lookup_spec and lookup_sum](../../Statement/RandomLookup.lean#L88), [Random.draw_sum, draw_partition and rejection_bound](../../Statement/RandomBlocks.lean#L79), [Random.sample_spec, sample_sum, conditional and failure](../../Statement/RandomSampler.lean#L27), [Random.subLaw_spec and tree_bound](../../Statement/RandomTree.lean#L29) |

The following earlier verified results supply the comparisons and conditional limit statements.

| Part | Source and verification |
| --- | --- |
| §§1–2, 4 and 6 | [W9](optimizer.md#formal-record), [streaming](../../Statement/Streaming.lean#L15-L78) at `e6d5475`, especially [Experiment.proposal](../../Statement/ProposalPrecision.lean#L43), [Experiment.rounded_integrals](../../Statement/DensityIntegral.lean#L51), [MW.online](../../Statement/OnlineOptimizer.lean#L10) and [Power.grid_budget](../../Statement/GridBudget.lean#L11). [Replay](../logs/streaming-e6d5475.log) |
| §§1, 4 and 8 | [W4](fourier.md#formal-record), [FourierTests.synthesis](../../Statement/Synthesis.lean#L17) at `01d1a31`, including [mixtureProof](../../Statement/Formal.lean#L13), [Transfer.row_bounds and tests](../../Statement/Exponents.lean#L65), [FourierTests.Cell, cell_tests and fourier_tests](../../Statement/FourierTests.lean#L39), [Transfer.interval and finite](../../Statement/Transfer.lean#L15), [FourierTests.Approved, margin and precision_limits](../../Statement/ScorePrecision.lean#L12). [Replay](../logs/synthesis-01d1a31.log) |
| §8, scalar success exponents | [W3](mixture-gap.md#formal-record), [Gap.sharp_gap](../../Statement/GapRates.lean#L126) and [Gap.linear_success](../../Statement/GapRecovery.lean#L77) at `722fa9d`. [Replay](../logs/gap-722fa9d.log) |

The independent reviews [A12](../attempts/A12_sampling_01.md#comparison-with-primary-sources) and [A13](../attempts/A13_arithmetic_01.md#primary-comparisons) compare related conditioning, multiplicative updates and rejection sampling with primary sources. No numerical experiment enters these results.
