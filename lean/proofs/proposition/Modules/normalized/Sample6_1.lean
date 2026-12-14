import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 77597520 (.node 33256080 (.node 17907120 (.leaf 0) .empty) (.node 63488880 (.leaf 41081040) .empty)) (.node 161164080 (.node 150630480 (.leaf 116396280) .empty) (.node 174594420 (.leaf 166280400) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 310390080 (.node 257297040 (.node 232792560 (.leaf 196978320) .empty) (.node 299304720 (.leaf 266048640) .empty)) (.node 340235280 (.node 332560800 (.leaf 317444400) .empty) (.leaf 365816880)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 190466640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 506666160 (.node 465585120 (.node 399072960 (.leaf 397116720) .empty) (.node 498841200 (.leaf 483492240) .empty)) (.node 543182640 (.node 529074000 (.leaf 523783260) .empty) (.leaf 581981400)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 731633760 (.node 656051760 (.node 640179540 (.leaf 631865520) .empty) (.node 722882160 (.leaf 698377680) .empty)) (.node 783029520 (.node 775975200 (.leaf 764889840) .empty) (.leaf 798145920)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 626749200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 387987600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 949077360 (.node 864658080 (.node 862701840 (.leaf 853572720) .empty) (.node 931170240 (.leaf 867681360) .empty)) (.node 989368380 (.node 972251280 (.leaf 964426320) .empty) (.node 994659120 (.leaf 992431440) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1163962800 (.node 1092334320 (.node 1086365280 (.leaf 1047566520) .empty) (.node 1121636880 (.leaf 1097450640) .empty)) (.node 1235591280 (.node 1230474960 (.leaf 1218737520) .empty) (.leaf 1241560320)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1008767760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1330243200 (.node 1280359080 (.node 1271405520 (.leaf 1263731040) .empty) (.node 1328286960 (.leaf 1319157840) .empty)) (.node 1414662480 (.node 1396755360 (.leaf 1333266480) .empty) (.leaf 1430011440)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 1557919440 (.node 1474352880 (.node 1460244240 (.leaf 1458016560) .empty) (.node 1551950400 (.leaf 1513151640) .empty)) (.node 1629547920 (.node 1587222000 (.leaf 1563035760) .empty) (.leaf 1684322640)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 1454953500 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1248614640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 805820400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 1793872080 (.node 1729316160 (.node 1727565840 (.leaf 1701176400) .empty) (.node 1784742960 (.leaf 1745944200) .empty)) (.node 1862340480 (.node 1798851600 (.leaf 1795828320) .empty) (.node 1895596560 (.leaf 1880247600) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2023504560 (.node 1939938000 (.node 1928852640 (.leaf 1925829360) .empty) (.node 2017535520 (.leaf 1978736760) .empty)) (.node 2052807120 (.node 2040358320 (.leaf 2028620880) .empty) (.leaf 2095133040)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 1920538620 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 2250328080 (.node 2166761520 (.node 2161645200 (.leaf 2149907760) .empty) (.node 2211529320 (.leaf 2193150960) .empty)) (.node 2269727460 (.node 2264436720 (.leaf 2261413440) .empty) (.leaf 2294669520)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 4755619440 (.node 4677014160 (.node 4668103440 (.leaf 2327925600) .empty) (.node 4733448720 (.leaf 4722363360) .empty)) (.node 4788875520 (.node 4781201040 (.leaf 4772247480) .empty) (.leaf 4803991920)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 2310018480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 2137458960 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 4955155920 (.node 4924458000 (.node 4921899840 (.leaf 4888643760) .empty) (.node 4946841900 (.leaf 4930969680) .empty)) (.node 5005040040 (.node 4970805840 (.leaf 4966241280) .empty) (.leaf 5043838800)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 5142599280 (.node 5103529200 (.node 5088180240 (.leaf 5080355280) .empty) (.node 5133688560 (.leaf 5121436320) .empty)) (.node 5237832600 (.node 5221204560 (.leaf 5199033840) .empty) (.leaf 5246786160)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 5057947440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 5390043120 (.node 5326841520 (.node 5320972800 (.leaf 5269577040) .empty) (.node 5387484960 (.leaf 5354228880) .empty)) (.node 5412427020 (.node 5403237840 (.leaf 5396554800) .empty) (.leaf 5420741040)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 5569114320 (.node 5509423920 (.node 5470625160 (.leaf 5436390960) .empty) (.node 5553765360 (.leaf 5533300080) .empty)) (.node 5664618960 (.node 5608184400 (.leaf 5587021440) .empty) (.leaf 5686789680)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 5431826400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 5254460640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 4855387680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 1696060080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 5786557920 (.node 5735162160 (.node 5720045760 (.leaf 5712371280) .empty) (.node 5761615860 (.leaf 5742216480) .empty)) (.node 5853070080 (.node 5819814000 (.leaf 5792426640) .empty) (.node 5862139920 (.leaf 5855628240) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 5936210280 (.node 5897411520 (.node 5886326160 (.leaf 5878012140) .empty) (.node 5919582240 (.leaf 5901976080) .empty)) (.node 5998885200 (.node 5975009040 (.leaf 5946791760) .empty) (.leaf 6019350480)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 5868822960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 6169002840 (.node 6138372240 (.node 6130204080 (.leaf 6073769520) .empty) (.node 6152374800 (.leaf 6148462320) .empty)) (.node 6207801600 (.node 6200747280 (.leaf 6177956400) .empty) (.leaf 6227200980)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 6351911280 (.node 6318655200 (.node 6285399120 (.leaf 6258011760) .empty) (.node 6327725040 (.leaf 6321213360) .empty)) (.node 6412376880 (.node 6401795400 (.leaf 6385167360) .empty) (.leaf 6440594160)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 6252143040 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 6052606560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 6607727280 (.node 6539354640 (.node 6518191680 (.leaf 6484935600) .empty) (.node 6603957360 (.leaf 6595789200) .empty)) (.node 6634587960 (.node 6617959920 (.leaf 6614047440) .empty) (.node 6666332400 (.leaf 6643541520) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 6786798480 (.node 6723596880 (.node 6717728160 (.leaf 6692786100) .empty) (.node 6784240320 (.leaf 6750984240) .empty)) (.node 6873506640 (.node 6867380520 (.leaf 6850752480) .empty) (.leaf 6877962000)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 6673386720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 7004939760 (.node 6950520720 (.node 6930055440 (.leaf 6917264640) .empty) (.node 6983776800 (.leaf 6970083120) .empty)) (.node 7079632560 (.node 7073312400 (.leaf 7061374320) .empty) (.leaf 7083545040)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 7294166880 (.node 7216569360 (.node 7158371220 (.leaf 7131917520) .empty) (.node 7252383600 (.leaf 7249825440) .empty)) (.node 7343547120 (.node 7339091760 (.leaf 7316337600) .empty) (.leaf 7371764400)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 7100173080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 6906179280 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 6464470320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 7507560060 (.node 7435668240 (.node 7416105840 (.leaf 7395640560) .empty) (.node 7470524880 (.leaf 7449361920) .empty)) (.node 7545217680 (.node 7538897520 (.leaf 7526959440) .empty) (.node 7565758200 (.leaf 7549130160) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 7759752000 (.node 7682154480 (.node 7623956340 (.leaf 7608641040) .empty) (.node 7717968720 (.leaf 7715410560) .empty)) (.node 7809132240 (.node 7791703920 (.leaf 7781922720) .empty) (.leaf 7837349520)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 7597502640 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 7973145180 (.node 7901253360 (.node 7881690960 (.leaf 7861225680) .empty) (.node 7936110000 (.leaf 7914947040) .empty)) (.node 8014715280 (.node 8004482640 (.leaf 7992544560) .empty) (.leaf 8031343320)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 8264135880 (.node 8225337120 (.node 8147739600 (.leaf 8074226160) .empty) (.node 8257289040 (.leaf 8247507840) .empty)) (.node 8302934640 (.node 8280763920 (.leaf 8274717360) .empty) (.leaf 8314020000)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 8070142080 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 7848434880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 8438730300 (.node 8366838480 (.node 8347276080 (.leaf 8343775440) .empty) (.node 8401695120 (.leaf 8380532160) .empty)) (.node 8480300400 (.node 8470067760 (.leaf 8458129680) .empty) (.leaf 8486346960)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 8740302480 (.node 8713092960 (.node 8613324720 (.leaf 8535727200) .empty) (.node 8729721000 (.leaf 8722874160) .empty)) (.node 8768519760 (.node 8756581680 (.leaf 8746349040) .empty) (.leaf 8779605120)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 8496928440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 8923714800 (.node 8867280240 (.node 8846117280 (.leaf 8809360560) .empty) (.node 8912629440 (.leaf 8904315420) .empty)) (.node 8951932080 (.node 8945885520 (.leaf 8935652880) .empty) (.leaf 8962513560)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 9222166800 (.node 9195306120 (.node 9188459280 (.leaf 9078909840) .empty) (.node 9211934160 (.leaf 9205887600) .empty)) (.node 9253504260 (.node 9245190240 (.leaf 9234104880) .empty) (.leaf 9311702400)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 9001312320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 8792395920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 8326810800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 7382849760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 5703417720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 6 1 2793510720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (6 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 465585120 =
      [0, 0, 0, 2793510720, 2793510720, 2793510720, 3724680960, 4888643760, 4888643760, 5819814000, 8380532160, 8613324720, 8613324720, 9311702400, 9311702400, 10475665200, 10475665200, 10475665200, 12105213120, 13269175920, 13269175920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 6 1 465585120 = 2793510720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 6 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 6 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 6 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 6 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 6 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 6 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 6 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 6 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 6 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 6 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 6 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 6 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 6 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 6 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 6 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 6 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 6 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 6 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 6 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 6 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 6 1 20 phases = true := by
  decide +kernel

theorem exactSample_6_1 :
    ramseyMaxGap ((6 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((2793510720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 6 1 (by decide) 2793510720 465585120 phases ?_ phasesBound witnessGap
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
