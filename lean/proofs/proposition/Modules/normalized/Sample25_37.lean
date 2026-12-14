import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 486748080 (.node 232792560 (.node 155195040 (.node 129329200 (.leaf 77597520) .empty) (.leaf 181060880)) (.node 407386980 (.leaf 359770320) (.leaf 451891440))) (.node 626749200 (.node 561440880 (.leaf 532097280) (.leaf 611080470)) (.node 670990320 (.leaf 659578920) (.leaf 698377680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1367656290 (.node 1163962800 (.node 1008767760 (.node 831402000 (.leaf 814773960) .empty) (.leaf 1130706720)) (.node 1307219760 (.leaf 1267426160) (.leaf 1319157840))) (.node 1571349780 (.node 1430011440 (.leaf 1396755360) (.leaf 1474352880)) (.node 1629547920 (.leaf 1587222000) (.leaf 1714199760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 780539760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2302059760 (.node 1987690320 (.node 1862340480 (.node 1823541720 (.leaf 1752070320) .empty) (.leaf 1939938000)) (.node 2095133040 (.leaf 2028620880) (.leaf 2250328080))) (.node 4815130320 (.node 4689107280 (.leaf 2327925600) (.leaf 4709572560)) (.node 5005040040 (.leaf 4888643760) (.leaf 5021668080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5664618960 (.node 5523532560 (.node 5354228880 (.node 5287716720 (.leaf 5237832600) .empty) (.leaf 5509423920)) (.node 5620277520 (.leaf 5561155600) (.leaf 5650510320))) (.node 5819814000 (.node 5777488080 (.leaf 5761615860) (.leaf 5783999760)) (.node 5965309350 (.leaf 5886326160) (.leaf 5966840880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5103529200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1729316160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6647520880 (.node 6518191680 (.node 6464470320 (.node 6285399120 (.leaf 6218886960) .empty) (.leaf 6484935600)) (.node 6595789200 (.leaf 6544057520) (.leaf 6621655040))) (.node 6877962000 (.node 6699252560 (.leaf 6673386720) (.leaf 6750984240)) (.node 6983776800 (.leaf 6925578660) (.leaf 7004939760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7517830320 (.node 7298731440 (.node 7177770600 (.node 7144940880 (.leaf 7083545040) .empty) (.leaf 7216569360)) (.node 7408280880 (.leaf 7349593680) (.leaf 7449361920))) (.node 7733886160 (.node 7627379760 (.leaf 7526959440) (.leaf 7682154480)) (.node 7837349520 (.leaf 7825411440) (.leaf 7878190320))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7061374320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8380532160 (.node 8186538360 (.node 8089541460 (.node 7948203120 (.leaf 7914947040) .empty) (.leaf 8147739600)) (.node 8280763920 (.leaf 8232391440) (.leaf 8359369200))) (.node 8613324720 (.node 8505882000 (.leaf 8438730300) (.leaf 8546812560)) (.node 8690922240 (.leaf 8642423790) (.leaf 8716788080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9078909840 (.node 8871983120 (.node 8820251440 (.leaf 8794385600) (.leaf 8846117280)) (.node 8923714800 (.leaf 8899838640) (.leaf 9029900880))) (.node 9234104880 (.node 9186352560 (.leaf 9145422000) (.leaf 9195306120)) (.node 9350501160 (.leaf 9311702400) (.leaf 9444726720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8768519760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7885847970 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6169002840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10010080080 (.node 9699690000 (.node 9586820880 (.node 9580309200 (.leaf 9544494960) .empty) (.leaf 9602693100)) (.node 9744031440 (.leaf 9713798640) (.leaf 9854885040))) (.node 10359268920 (.node 10260779760 (.leaf 10043336160) (.leaf 10342640880)) (.node 10562962410 (.leaf 10475665200) (.leaf 10641945600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11018847840 (.node 10889518640 (.node 10831700880 (.node 10814272560 (.leaf 10766655900) .empty) (.leaf 10863652800)) (.node 10967116160 (.leaf 10941250320) (.leaf 10992982000))) (.node 11068228080 (.node 11050799760 (.leaf 11044713680) (.leaf 11057646600)) (.node 11115844740 (.leaf 11096445360) (.leaf 11240555040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10722151440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12138469200 (.node 11839164480 (.node 11539859760 (.node 11523231720 (.leaf 11406835440) .empty) (.leaf 11621720880)) (.node 12027615600 (.leaf 11872420560) (.leaf 12092960880))) (.node 12302191440 (.node 12279807540 (.leaf 12168702000) (.leaf 12295679760)) (.node 12437773920 (.leaf 12338005680) (.leaf 12531999480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13062249200 (.node 12982662000 (.node 12803590800 (.node 12737078640 (.leaf 12687194520) .empty) (.leaf 12958785840)) (.node 13010517520 (.leaf 13003127280) (.leaf 13036383360))) (.node 13191578400 (.node 13113980880 (.leaf 13088115040) (.leaf 13165712560)) (.node 13269175920 (.leaf 13240076850) (.leaf 13335688080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12648395760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11319538230 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13734761040 (.node 13601736720 (.node 13523131440 (.node 13501968480 (.leaf 13443770340) .empty) (.leaf 13579566000)) (.node 13663132560 (.leaf 13650109200) (.leaf 13695962280))) (.node 14057089200 (.node 13967553600 (.leaf 13934297520) (.leaf 14004310320)) (.node 14200346160 (.leaf 14145571440) (.leaf 14255120880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14798955600 (.node 14665931280 (.node 14474219760 (.node 14433138720 (.leaf 14364670320) .empty) (.leaf 14532906960)) (.node 14737559760 (.leaf 14704730040) (.leaf 14750583120))) (.node 14956921980 (.node 14877560880 (.leaf 14821126320) (.leaf 14898723840)) (.node 15065004240 (.leaf 15004538640) (.leaf 15131516400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14355541200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15397565040 (.node 15260845600 (.node 15209113920 (.node 15183248080 (.leaf 15160615470) .empty) (.leaf 15234979760)) (.node 15338443120 (.leaf 15286711440) (.leaf 15364308960))) (.node 15713497800 (.node 15597101520 (.leaf 15418030320) (.leaf 15663613680)) (.node 15917191290 (.leaf 15868692840) (.leaf 15996174480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 16358968080 (.node 16217881680 (.node 16105012560 (.leaf 16098500880) (.leaf 16120884780)) (.node 16262223120 (.leaf 16231990320) (.leaf 16321345040))) (.node 16778971440 (.node 16528271760 (.leaf 16373076720) (.leaf 16594783920)) (.node 16877460600 (.leaf 16860832560) (.leaf 16993856880))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16062686640 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15156020880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13376618640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9459843120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 17537039520 (.node 17407710320 (.node 17355978640 (.node 17304246960 (.leaf 17160137280) .empty) (.leaf 17381844480)) (.node 17459442000 (.leaf 17433576160) (.leaf 17511173680))) (.node 17678540880 (.node 17586419760 (.leaf 17568991440) (.leaf 17634036420)) (.node 17788090320 (.leaf 17758746720) (.leaf 17837729910))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 18357356160 (.node 18058051440 (.node 17925027120 (.node 17897639760 (.leaf 17886228360) .empty) (.leaf 18041423400)) (.node 18219080880 (.leaf 18139912560) (.leaf 18235417200))) (.node 18545807280 (.node 18494075600 (.leaf 18390612240) (.leaf 18533869200)) (.node 18623404800 (.leaf 18594305730) (.leaf 18656660880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 17853398640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 19214339760 (.node 18955965600 (.node 18856197360 (.node 18813871440 (.leaf 18797999220) .empty) (.leaf 18940849200)) (.node 19088989920 (.leaf 19050191160) (.leaf 19166587440))) (.node 19528709200 (.node 19321782480 (.leaf 19255270320) (.leaf 19476977520)) (.node 19580440880 (.leaf 19554575040) (.leaf 19632172560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 20252952720 (.node 20058958920 (.node 20020160160 (.node 19894810320 (.leaf 19853879760) .empty) (.leaf 20041323120)) (.node 20153184480 (.leaf 20130430320) (.leaf 20168300880))) (.node 20452489200 (.node 20311150860 (.leaf 20295278640) (.leaf 20408147760)) (.node 20514844350 (.leaf 20485745280) (.leaf 20563342800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 19787367600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 18701002320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 21101960880 (.node 20951330400 (.node 20751793920 (.node 20718537840 (.leaf 20666806160) .empty) (.leaf 20873732880)) (.node 21051098640 (.leaf 20992411440) (.leaf 21067726680))) (.node 21255751440 (.node 21211510320 (.leaf 21184122960) (.leaf 21222921720)) (.node 21317147280 (.leaf 21282140880) (.leaf 21321059760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 21882500640 (.node 21701439760 (.node 21522730320 (.node 21475113660 (.leaf 21395752560) .empty) (.leaf 21649708080)) (.node 21753171440 (.leaf 21727305600) (.leaf 21804903120))) (.node 22231689480 (.node 21936222000 (.leaf 21915756720) (.leaf 22115293200)) (.node 22330178640 (.leaf 22248317520) (.leaf 22435382970))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 21339318000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 22877159760 (.node 22736073360 (.node 22639076460 (.node 22616692560 (.leaf 22580878320) .empty) (.leaf 22697274600)) (.node 22787805040 (.leaf 22750182000) (.leaf 22846926960))) (.node 23046463440 (.node 22988265300 (.leaf 22891268400) (.leaf 23010649200)) (.node 23191958790 (.leaf 23112975600) (.leaf 23193490320))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 23900036160 (.node 23711585040 (.node 23512048560 (.leaf 23395652280) (.leaf 23691119760)) (.node 23822438640 (.leaf 23744841120) (.leaf 23874170320))) (.node 24152228100 (.node 23977633680 (.leaf 23925902000) (.leaf 24104611440)) (.node 24288023760 (.leaf 24231589200) (.leaf 24310194480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 23379024240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 22514366160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 20575280880 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 24676011360 (.node 24525380880 (.node 24415831440 (.node 24404420040 (.leaf 24371590320) .empty) (.leaf 24443218800)) (.node 24576243120 (.leaf 24559615080) (.leaf 24634930320))) (.node 24960535600 (.node 24753608880 (.leaf 24744479760) (.leaf 24908803920)) (.node 25063998960 (.leaf 25052060880) (.leaf 25112497410))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 25586018640 (.node 25374389040 (.node 25316190900 (.node 25219194000 (.leaf 25174852560) .empty) (.leaf 25332063120)) (.node 25474157280 (.leaf 25459040880) (.leaf 25568382840))) (.node 25773462000 (.node 25665379740 (.leaf 25607181600) (.leaf 25732531440)) (.node 25869073230 (.leaf 25839974160) (.leaf 25917571680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 25141596480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 26372071440 (.node 26098632560 (.node 26046900880 (.node 26021035040 (.leaf 25995169200) .empty) (.leaf 26072766720)) (.node 26256550320 (.leaf 26150364240) (.leaf 26305559280))) (.node 26577150600 (.node 26460754320 (.leaf 26413002000) (.leaf 26538351840)) (.node 26686492560 (.leaf 26671376160) (.leaf 26771144400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 27133266160 (.node 26940448080 (.node 26829342540 (.leaf 26813470320) (.leaf 26926339440)) (.node 27081534480 (.leaf 26970680880) (.leaf 27093472560))) (.node 27487429200 (.node 27269985600 (.leaf 27236729520) (.leaf 27408260880)) (.node 27585918360 (.leaf 27569290320) (.leaf 27702314640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 26806958640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 25943437520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 28167899760 (.node 28040922000 (.node 27948800880 (.node 27868595040 (.leaf 27839251440) .empty) (.leaf 27993305340)) (.node 28090302240 (.leaf 28058350320) (.leaf 28116168080))) (.node 28271363120 (.node 28219631440 (.leaf 28193765600) (.leaf 28245497280)) (.node 28467204480 (.leaf 28323094800) (.leaf 28517088600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 29395351440 (.node 29099070000 (.node 28848370320 (.node 28766509200 (.leaf 28749881160) .empty) (.leaf 29065813920)) (.node 29319610320 (.leaf 29254265040) (.leaf 29365118640))) (.node 29564655120 (.node 29522329200 (.leaf 29506456980) (.leaf 29528840880)) (.node 29710150470 (.leaf 29631167280) (.leaf 29758648920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 28633484880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 30366496160 (.node 30229776720 (.node 30030240240 (.node 29963728080 (.leaf 29913843960) .empty) (.leaf 30209311440)) (.node 30288898640 (.leaf 30263032800) (.leaf 30340630320))) (.node 30466726290 (.node 30418227840 (.leaf 30392362000) (.leaf 30444093680)) (.node 30495825360 (.leaf 30471320880) (.leaf 30562337520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 30922611720 (.node 30806215440 (.node 30728617920 (.leaf 30670419780) (.leaf 30749780880)) (.node 30876758640 (.leaf 30828386160) (.leaf 30889782000))) (.node 31262671440 (.node 31160946960 (.leaf 30961410480) (.leaf 31194203040)) (.node 31372220880 (.leaf 31283738640) (.leaf 31426995600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 30622803120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 29875045200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 27789611850 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 24345200880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17067370320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 25 37 12570798240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (37 * (maximumGapScale / 10) : ℕ) 10941250320 =
      [0, 0, 1396755360, 1396755360, 1862340480, 1862340480, 2327925600, 6052606560, 6052606560, 18623404800, 18623404800, 20951330400, 20951330400, 25141596480, 25141596480, 31659788160, 31659788160, 38643564960, 38643564960, 51214363200, 51214363200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 37 10941250320 = 12570798240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 25 37 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 25 37 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 25 37 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 25 37 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 25 37 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 25 37 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 25 37 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 25 37 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 25 37 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 25 37 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 25 37 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 25 37 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 25 37 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 25 37 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 25 37 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 25 37 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 25 37 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 25 37 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 25 37 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 25 37 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 25 37 20 phases = true := by
  decide +kernel

theorem exactSample_25_37 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ)/10) =
      ((12570798240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 25 37 (by decide) 12570798240 10941250320 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
