# 马–杨猜想：Lean 4 完整版

入口是 [`MaYang.MainTheorem.ma_yang_conjectures`](MaYang/MainTheorem.lean)。
这里的基态能量按原谐振阱接触哈密顿量的二次型取下确界，
使用复值费米波函数和完整的固定总自旋扇区。

主定理涵盖原题的缩放极限、零耦合值、强排斥极限及强吸引二次主项，
并给出强吸引侧的一致有界余项；不主张余项趋零。
这份形式化不等于逐条验证仓库中谱闭合专篇的全部结论。

用项目锁定的 Lean 4.19.0，在本目录运行：

```sh
lake build
lake env lean tools/FinalAxiomAudit.lean
lake env lean tools/IndependentAcceptance.lean
```

干净构建通过，主定理[公理审计](verification/axiom-audit.txt)只列出
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry` 或额外公理。
