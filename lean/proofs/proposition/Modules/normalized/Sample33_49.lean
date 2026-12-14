import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 268606800 (.node 178017840 (.leaf 166280400) (.leaf 232792560)) (.node 397116720 (.leaf 349188840) (.leaf 598609440))) (.node 1105764660 (.node 1030938480 (.leaf 853572720) (.leaf 1092334320)) (.node 1163962800 (.leaf 1134863730) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1916061840 (.node 1629547920 (.node 1513151640 (.leaf 1463267520) (.leaf 1605043440)) (.node 1895596560 (.leaf 1862340480) .empty)) (.node 4696932240 (.node 2250328080 (.leaf 2095133040) (.leaf 2327925600)) (.node 4743148410 (.leaf 4714049340) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5210971920 (.node 5043838800 (.node 4916031120 (.leaf 4888643760) (.leaf 4921899840)) (.node 5199033840 (.leaf 5121436320) .empty)) (.node 5819814000 (.node 5354228880 (.leaf 5221204560) (.leaf 5648282640)) (.node 6085862640 (.leaf 5936210280) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7001683920 (.node 6595789200 (.node 6218886960 (.leaf 6177956400) (.leaf 6285399120)) (.node 6950520720 (.leaf 6750984240) .empty)) (.node 7129272150 (.node 7094046960 (.leaf 7083545040) (.leaf 7100173080)) (.node 7216569360 (.leaf 7158371220) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6169002840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4772247480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8070142080 (.node 7914947040 (.node 7825411440 (.leaf 7815178800) (.leaf 7837349520)) (.node 7992544560 (.leaf 7948203120) .empty)) (.node 8380532160 (.node 8302934640 (.leaf 8147739600) (.leaf 8322334020)) (.node 8613324720 (.leaf 8546812560) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9215846640 (.node 8846117280 (.node 8729721000 (.leaf 8679836880) (.leaf 8777648880)) (.node 9078909840 (.leaf 8996747760) .empty)) (.node 9434945520 (.node 9389299920 (.leaf 9311702400) (.leaf 9411470640)) (.node 9486296820 (.leaf 9472866480) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8649138960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10296594000 (.node 10010080080 (.node 9691521840 (.leaf 9544494960) (.leaf 9777287520)) (.node 10276128720 (.leaf 10242872640) .empty)) (.node 10630860240 (.node 10409153040 (.leaf 10359268920) (.leaf 10475665200)) (.node 10737556830 (.leaf 10708457760) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11140786800 (.node 11096445360 (.node 10863652800 (.leaf 10786055280) (.leaf 10941250320)) (.node 11137286160 (.leaf 11120321520) .empty)) (.node 11523231720 (.node 11263578480 (.leaf 11174042880) (.leaf 11406835440)) (.node 11872420560 (.leaf 11573115840) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10766655900 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9515395890 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7682154480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12870102960 (.node 12338005680 (.node 12005444880 (.leaf 11988816840) (.leaf 12087306000)) (.node 12803590800 (.leaf 12437773920) .empty)) (.node 13152779640 (.node 13094581500 (.leaf 12911033520) (.leaf 13123680570)) (.node 13296563280 (.leaf 13269175920) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13851157320 (.node 13579566000 (.node 13501968480 (.leaf 13424370960) (.leaf 13515662160)) (.node 13734761040 (.leaf 13657163520) .empty)) (.node 14167090080 (.node 13953859920 (.leaf 13889956080) (.leaf 13967553600)) (.node 14316742440 (.leaf 14200346160) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13302432000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15180525360 (.node 14665931280 (.node 14558488560 (.leaf 14374940580) (.leaf 14599419120)) (.node 15131516400 (.leaf 15031748160) .empty)) (.node 15538903380 (.node 15464077200 (.leaf 15382216080) (.leaf 15480705240)) (.node 15896406240 (.leaf 15597101520) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16528271760 (.node 16295479200 (.node 16195710960 (.leaf 16062686640) (.leaf 16205943600)) (.node 16373076720 (.leaf 16328735280) .empty)) (.node 16731965250 (.node 16683466800 (.leaf 16605869280) (.leaf 16702866180)) (.node 16838661840 (.leaf 16761064320) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15946290360 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14345841510 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 17459442000 (.node 17172928080 (.node 17060369040 (.leaf 17029671120) (.leaf 17110253160)) (.node 17226649440 (.leaf 17193393360) .empty)) (.node 17925027120 (.node 17778000240 (.leaf 17692234560) (.leaf 17815477680)) (.node 18034576560 (.leaf 17996655600) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18739801080 (.node 18472774320 (.node 18253675440 (.leaf 18157819680) (.leaf 18390612240)) (.node 18656660880 (.leaf 18623404800) .empty)) (.node 18922709520 (.node 18820383120 (.leaf 18789685200) (.leaf 18856197360)) (.node 19118088990 (.leaf 19088989920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18058051440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19554575040 (.node 19399380000 (.node 19223764560 (.leaf 19166587440) (.leaf 19321782480)) (.node 19521318960 (.leaf 19476977520) .empty)) (.node 19787367600 (.node 19644110640 (.leaf 19632172560) (.leaf 19654343280)) (.node 20252952720 (.leaf 19903763880) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20873732880 (.node 20467838160 (.node 20369349000 (.leaf 20340249930) (.leaf 20385977040)) (.node 20718537840 (.leaf 20519001360) .empty)) (.node 21383659440 (.node 21250635120 (.leaf 21184122960) (.leaf 21291565680)) (.node 21649708080 (.leaf 21533311800) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 20311150860 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19147188060 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16993856880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11930618700 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 22348085760 (.node 22115293200 (.node 21882500640 (.leaf 21821239440) (.leaf 21960098160)) (.node 22270488240 (.leaf 22192890720) (.leaf 22334392080))) (.node 22580878320 (.node 22547622240 (.leaf 22425683280) (.leaf 22553490960)) (.node 22726373670 (.leaf 22697274600) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 23162859720 (.node 22991688720 (.node 22939020720 (.leaf 22772589840) (.leaf 22979951280)) (.node 23082277680 (.leaf 23046463440) .empty)) (.node 23667243600 (.node 23412280320 (.leaf 23267003760) (.leaf 23512048560)) (.node 23906005200 (.leaf 23844609360) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 22755472740 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 24676011360 (.node 24276938400 (.node 23977633680 (.leaf 23948534610) (.leaf 24210426240)) (.node 24443218800 (.leaf 24326822520) .empty)) (.node 25063998960 (.node 24729732720 (.leaf 24709267440) (.leaf 24908803920)) (.node 25219194000 (.leaf 25141596480) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26006254560 (.node 25839974160 (.node 25573925520 (.leaf 25553460240) (.leaf 25607181600)) (.node 25956370440 (.leaf 25864478640) .empty)) (.node 26363757420 (.node 26305559280 (.leaf 26072766720) (.leaf 26334658350)) (.node 26438583600 (.leaf 26377187760) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 25374389040 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 23919435540 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27170217360 (.node 26870912640 (.node 26771144400 (.leaf 26538351840) (.leaf 26853306480)) (.node 27120333240 (.leaf 27072405360) .empty)) (.node 27303241680 (.node 27236729520 (.leaf 27200915280) (.leaf 27291504240)) (.node 27469522080 (.leaf 27310242960) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28024642800 (.node 27857509680 (.node 27585918360 (.leaf 27527720220) (.leaf 27702314640)) (.node 28012704720 (.leaf 27935107200) .empty)) (.node 28691683020 (.node 28167899760 (.leaf 28034875440) (.leaf 28633484880)) (.node 28749881160 (.leaf 28720782090) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 27510603120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 29564655120 (.node 29099070000 (.node 28991627280 (.leaf 28899533520) (.leaf 29032557840)) (.node 29409460080 (.leaf 29215466280) .empty)) (.node 29897215920 (.node 29764191600 (.leaf 29631167280) (.leaf 29815354800)) (.node 29913843960 (.leaf 29907717840) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 30728617920 (.node 30628849680 (.node 30030240240 (.leaf 29972042100) (.leaf 30495825360)) (.node 30651020400 (.leaf 30639082320) .empty)) (.node 31136004900 (.node 30961410480 (.leaf 30806215440) (.leaf 31077806760)) (.node 31353482160 (.leaf 31194203040) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 29942943030 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28848370320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 26460754320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 31810418640 (.node 31493507760 (.node 31426995600 (.leaf 31372220880) (.leaf 31462809840)) (.node 31591319760 (.leaf 31543391880) .empty)) (.node 32202970800 (.node 32029517520 (.leaf 31892580720) (.leaf 32125373280)) (.node 32286537360 (.leaf 32225141520) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 33056543520 (.node 32657470560 (.node 32358165840 (.leaf 32329066770) (.leaf 32590958400)) (.node 32823750960 (.leaf 32707354680) .empty)) (.node 33444531120 (.node 33110264880 (.leaf 33089799600) (.leaf 33289336080)) (.node 33551227710 (.leaf 33522128640) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 32299967700 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 33954457680 (.node 33910116240 (.node 33677323680 (.leaf 33599726160) (.leaf 33754921200)) (.node 33950957040 (.leaf 33933992400) .empty)) (.node 34386786720 (.node 34220506320 (.leaf 33987713760) (.leaf 34336902600)) (.node 34744289580 (.leaf 34686091440) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 35617261680 (.node 35151676560 (.node 34900976880 (.leaf 34819115760) (.leaf 34996481520)) (.node 35396721360 (.leaf 35251444800) .empty)) (.node 35908252380 (.node 35724704400 (.leaf 35683773840) (.leaf 35891135280)) (.node 35966450520 (.leaf 35937351450) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 34757719920 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 33580326780 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 36470834400 (.node 36315639360 (.node 36116102880 (.leaf 36110234160) (.leaf 36238041840)) (.node 36393236880 (.leaf 36329333040) .empty)) (.node 36897620760 (.node 36703626960 (.leaf 36548431920) (.leaf 36781224480)) (.node 37014017040 (.leaf 36980760960) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 38144723760 (.node 37845419040 (.node 37413090000 (.leaf 37372159440) (.leaf 37479602160)) (.node 37994196240 (.leaf 37945187280) .empty)) (.node 38323475190 (.node 38277748080 (.leaf 38195886960) (.leaf 38294376120)) (.node 38410772400 (.leaf 38352574260) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 37130413320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 39186747600 (.node 39031552560 (.node 39009381840 (.leaf 38876357520) (.leaf 39019614480)) (.node 39142406160 (.leaf 39109150080) .empty)) (.node 39497137680 (.node 39341942640 (.leaf 39264345120) (.leaf 39439960560)) (.node 39545636130 (.leaf 39516537060) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 40273112880 (.node 39923924040 (.node 39843342000 (.leaf 39807527760) (.leaf 39874039920)) (.node 40040320320 (.leaf 40007064240) .empty)) (.node 40629148560 (.node 40505905440 (.leaf 40410049680) (.leaf 40605673680)) (.node 40738698000 (.leaf 40667069520) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 39574735200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 38759961240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 36082846800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 31360483440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 21682964160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 33 49 18157819680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (49 * (maximumGapScale / 10) : ℕ) 13734761040 =
      [0, 0, 2327925600, 3724680960, 3724680960, 5121436320, 5121436320, 9777287520, 9777287520, 27935107200, 27935107200, 30263032800, 30263032800, 36315639360, 36315639360, 44696171520, 44696171520, 51679948320, 51679948320, 69837768000, 69837768000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 49 13734761040 = 18157819680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 33 49 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 33 49 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 33 49 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 33 49 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 33 49 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 33 49 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 33 49 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 33 49 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 33 49 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 33 49 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 33 49 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 33 49 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 33 49 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 33 49 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 33 49 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 33 49 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 33 49 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 33 49 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 33 49 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 33 49 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 33 49 20 phases = true := by
  decide +kernel

theorem exactSample_33_49 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((49 : ℕ) : ℝ)/10) =
      ((18157819680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 33 49 (by decide) 18157819680 13734761040 phases ?_ phasesBound witnessGap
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
