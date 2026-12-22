# 不变生成树：Ortiz-Aquino 与 Gabbard 的一个猜想

[English](README.md)

本仓库解决了 A. Ortiz-Aquino、M. Gabbard 的论文 *Counting Invariant Spanning Trees of Symmetric Graphs*（[arXiv:2612.31667v1](https://arxiv.org/abs/2612.31667)，2026-12-18）中的 Conjecture 1。

猜想说：顶点数 n ≥ 5 时，在自同构群非平凡的图中，不变生成树最多的图只能是自同构群为 Z₂、且恰有 n−2 个不动点的图。“不变生成树”指被图的每个自同构整体保持的生成树。

**结论：n = 5 时不成立，n ≥ 6 时全部成立。**

## 现状

- 证明、Lean 形式化和程序由 Anthropic 的 AI 模型 Claude 应仓库所有者的要求完成。
- **目前还没有数学工作者审阅过。** 发现错误请提 issue。
- 定理 A、B 已在 Lean 4 中完整形式化，定理 C 只有纸面证明。
- 2026-12-22 检索 arXiv、网页和 GitHub，没有找到更早的解答，但不能排除未公开或尚未收录的工作。

## 结果

记 τ̃(G) 为不变生成树的个数，M(n) 为 n 点连通、自同构群非平凡的图中 τ̃ 的最大值。

- **定理 A**：n = 5 时猜想不成立。扇图 K₁∨P₄ 有 3 棵不变生成树，但只有 1 个不动点；不动点数为 3 的 5 点图至多 2 棵。
- **定理 B**：n ≥ 6 时猜想成立。
- **定理 C**：M(n) = (e⁻²+o(1))·(n−2)^(n−3)。

n = 5 的例外在原论文的数据里已经能看到：原文列出的 n = 5 唯一极大图（graph6 码 `DU{`）就是这个扇图。这里的新内容主要是 n ≥ 6 的证明和渐近式。

## 内容

- [`PROOF.zh.md`](PROOF.zh.md)：完整中文证明（[英文版](PROOF.md)）。
- [`lean/`](lean/)：定理 A、B 的 Lean 4 形式化。
- [`verify/`](verify/)：两个不共用代码的枚举程序和不等式核对，附输出。

编译和运行方法见[英文说明](README.md#checking-it-yourself)。

## 许可证

采用 [Apache License 2.0](LICENSE)。
