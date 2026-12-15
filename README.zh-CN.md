# 强力数等差数列的最优公差指数

[英文手稿](paper.pdf) · [LaTeX 源码](paper/main.tex) · [文献](paper/references.tex) · [Lean 证明](lean/) · [验证记录](lean/evidence/verify.log) · [English](README.md)

**2026 年 12 月 15 日的研究手稿，仅发布于 GitHub，未经同行评审。**

如果一个正整数的每个素因子的平方也整除它，就称它为强力数。考虑所有首项 $N$ 和公差 $d$ 均为正整数、每项都是强力数的 $m$ 项等差数列。无需互素，也允许相邻两项之间存在其他强力数。

对每个固定的 $m\ge4$，问公差相对于首项可以有多小。若存在同一常数 $B>0$，使无穷多组不同的 $(N,d)$ 满足 $d\le BN^r$，则称指数 $r$ 可达。令 $\theta_m$ 是 $(0,1)$ 中可达指数的下确界。本文得到

$$
\theta_m=\frac{2m-4}{2m-3}.
$$

例如，四项的答案是 $4/5$。存在无穷多组解满足 $d\le B N^{4/5}$。同时，对任意 $\delta>0$，所有首项充分大的四项数列都满足 $d\ge N^{4/5-\delta}$。已有构造带有对数改进，因此不能把后一条下界加强为统一的 $d\ge cN^{4/5}$。

## 本文贡献

[Chan](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=3) 提出缩小指数范围。[Bajpai、Bennett 和 Chan](https://arxiv.org/pdf/2302.03113#page=20) 已证明一般项数的上界。本文将他们的根基估计对约分后的整个乘积应用一次，得到与上界匹配的下界。

在 $d\le N$ 时，保留 $g=\gcd(N,d)$ 可得

$$
N^{2m-4-\varepsilon}\ll_{m,\varepsilon}d^4g^{2m-7}.
$$

这说明沿任何达到最优对数指数的数列族，$d/g=N^{o(1)}$。把连续偏移换成含零的任意固定非负整数偏移集，最优指数仍只取决于偏移量的个数。文中标明了已有三项整除技巧、多项式方法和构造的来源，未主张全球首证。

## 形式化范围

纸面论证使用经典 $abc$ 不等式。完整 Lean 工程调用 [OpenAI 的整数 $abc$ 证明](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC)，最终声明无须假设 $abc$。建议先读 [`Sharp.elementary`](lean/Sharp.lean) 以及[附录 A](paper.pdf#page=4)。在项目根目录运行以下命令可复查。

```sh
cd lean
python verify.py --cache --replay
```

工具链、定理对应关系、标准公理清单和内核重放范围见[英文验证指南](lean/README.md)。

人类参与者提出研究任务并确定工作方向。OpenAI 的 ChatGPT 与 Codex 智能体完成了数学推导、文献检索、手稿撰写和 Lean 形式化。本文无个人署名。上游代码保留[原许可证](lean/LICENSE-OAI)。
