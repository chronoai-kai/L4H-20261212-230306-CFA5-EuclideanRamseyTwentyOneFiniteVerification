import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 161164080 (.node 41081040 (.node 33256080 (.leaf 0) .empty) (.node 116396280 (.leaf 77597520) .empty)) (.node 266048640 (.node 232792560 (.leaf 190466640) .empty) (.node 340235280 (.leaf 299304720) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 581981400 (.node 498841200 (.node 465585120 (.leaf 399072960) .empty) (.node 543182640 (.leaf 506666160) .empty)) (.node 698377680 (.node 656051760 (.leaf 626749200) .empty) (.leaf 731633760)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 387987600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 964426320 (.node 864658080 (.node 853572720 (.leaf 805820400) .empty) (.node 931170240 (.leaf 867681360) .empty)) (.node 1008767760 (.node 992431440 (.leaf 972251280) .empty) (.node 1086365280 (.leaf 1047566520) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1319157840 (.node 1218737520 (.node 1163962800 (.leaf 1121636880) .empty) (.node 1271405520 (.leaf 1230474960) .empty)) (.node 1396755360 (.node 1333266480 (.leaf 1330243200) .empty) (.leaf 1430011440)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1092334320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 764889840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1684322640 (.node 1557919440 (.node 1551950400 (.leaf 1513151640) .empty) (.node 1629547920 (.leaf 1587222000) .empty)) (.node 1795828320 (.node 1784742960 (.leaf 1696060080) .empty) (.node 1862340480 (.leaf 1798851600) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2149907760 (.node 2023504560 (.node 2017535520 (.leaf 1928852640) .empty) (.node 2095133040 (.leaf 2052807120) .empty)) (.node 2261413440 (.node 2250328080 (.leaf 2161645200) .empty) (.leaf 2264436720)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1895596560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2518392240 (.node 2394437760 (.node 2361181680 (.leaf 2327925600) .empty) (.node 2489089680 (.leaf 2462700240) .empty)) (.node 2627230320 (.node 2615492880 (.leaf 2560718160) .empty) (.node 2715913200 (.leaf 2638315680) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2928285360 (.node 2793510720 (.node 2775603600 (.leaf 2730021840) .empty) (.node 2861979120 (.leaf 2860022880) .empty)) (.node 3092815440 (.node 3026303280 (.leaf 2954674800) .empty) (.leaf 3103900800)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2726998560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2310018480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1458016560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3327564240 (.node 3241188720 (.node 3195606960 (.leaf 3181498320) .empty) (.node 3325608000 (.leaf 3259095840) .empty)) (.node 3491888400 (.node 3420259920 (.leaf 3407236560) .empty) (.node 3569485920 (.leaf 3558400560) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 3793149360 (.node 3706773840 (.node 3661192080 (.leaf 3647083440) .empty) (.node 3791193120 (.leaf 3724680960) .empty)) (.node 3932969040 (.node 3924217440 (.leaf 3872821680) .empty) (.leaf 3957473520)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 3608284680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4256778240 (.node 4126777200 (.node 4112668560 (.leaf 4073869800) .empty) (.node 4190266080 (.leaf 4172358960) .empty)) (.node 4338406800 (.node 4290034320 (.leaf 4258734480) .empty) (.node 4398554160 (.leaf 4389802560) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 4637944080 (.node 4505220720 (.node 4489570800 (.leaf 4458872880) .empty) (.node 4592362320 (.leaf 4539454920) .empty)) (.node 4755619440 (.node 4722363360 (.leaf 4655851200) .empty) (.leaf 4803991920)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 4423058640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4023985680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 5057947440 (.node 4955155920 (.node 4924458000 (.leaf 4888643760) .empty) (.node 5005040040 (.leaf 4970805840) .empty)) (.node 5199033840 (.node 5121436320 (.leaf 5103529200) .empty) (.node 5269577040 (.leaf 5221204560) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 5569114320 (.node 5403237840 (.node 5390043120 (.leaf 5354228880) .empty) (.node 5436390960 (.leaf 5420741040) .empty)) (.node 5686789680 (.node 5664618960 (.leaf 5587021440) .empty) (.leaf 5735162160)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 5320972800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 5901976080 (.node 5855628240 (.node 5819814000 (.leaf 5786557920) .empty) (.node 5886326160 (.leaf 5868822960) .empty)) (.node 6052606560 (.node 5946791760 (.leaf 5919582240) .empty) (.node 6148462320 (.leaf 6130204080) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 6351911280 (.node 6252143040 (.node 6207801600 (.leaf 6200747280) .empty) (.node 6321213360 (.leaf 6285399120) .empty)) (.node 6518191680 (.node 6412376880 (.leaf 6385167360) .empty) (.leaf 6595789200)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 6152374800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 5742216480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 4855387680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3142699560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 6717728160 (.node 6634587960 (.node 6617959920 (.leaf 6614047440) .empty) (.node 6673386720 (.leaf 6666332400) .empty)) (.node 6850752480 (.node 6786798480 (.leaf 6750984240) .empty) (.node 6877962000 (.leaf 6873506640) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 7131917520 (.node 7079632560 (.node 7073312400 (.leaf 7061374320) .empty) (.node 7100173080 (.leaf 7083545040) .empty)) (.node 7294166880 (.node 7252383600 (.leaf 7216569360) .empty) (.leaf 7316337600)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 6983776800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 7549130160 (.node 7526959440 (.node 7449361920 (.leaf 7343547120) .empty) (.node 7545217680 (.leaf 7538897520) .empty)) (.node 7682154480 (.node 7597502640 (.leaf 7565758200) .empty) (.node 7759752000 (.leaf 7717968720) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 8014715280 (.node 7914947040 (.node 7809132240 (.leaf 7791703920) .empty) (.node 8004482640 (.leaf 7992544560) .empty)) (.node 8225337120 (.node 8147739600 (.leaf 8031343320) .empty) (.leaf 8247507840)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 7781922720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 7339091760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 8458129680 (.node 8302934640 (.node 8280763920 (.leaf 8274717360) .empty) (.node 8380532160 (.leaf 8343775440) .empty)) (.node 8486346960 (.node 8480300400 (.leaf 8470067760) .empty) (.node 8613324720 (.leaf 8496928440) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 8809360560 (.node 8746349040 (.node 8740302480 (.leaf 8722874160) .empty) (.node 8768519760 (.leaf 8756581680) .empty)) (.node 8935652880 (.node 8923714800 (.leaf 8846117280) .empty) (.leaf 8945885520)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 8713092960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 9234104880 (.node 9205887600 (.node 9188459280 (.leaf 9078909840) .empty) (.node 9222166800 (.leaf 9211934160) .empty)) (.node 18644567760 (.node 18635657040 (.leaf 9311702400) .empty) (.node 18701002320 (.leaf 18689916960) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 19047908880 (.node 18898523280 (.node 18856197360 (.leaf 18822941280) .empty) (.node 19011392400 (.leaf 18972593640) .empty)) (.node 19101242160 (.node 19088989920 (.leaf 19055733840) .empty) (.leaf 19110152880)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 18748754640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 8951932080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 8257289040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 19476977520 (.node 19294395120 (.node 19288526400 (.leaf 19214339760) .empty) (.node 19364108400 (.leaf 19321782480) .empty)) (.node 19554575040 (.node 19521318960 (.leaf 19500853680) .empty) (.node 19632172560 (.leaf 19575738000) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 19887135840 (.node 19759980240 (.node 19754111520 (.leaf 19709770080) .empty) (.node 19829693520 (.leaf 19787367600) .empty)) (.node 19986904080 (.node 19966438800 (.leaf 19942562640) .empty) (.leaf 20020160160)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 19679924880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 20252952720 (.node 20175355200 (.node 20145510000 (.leaf 20105925840) .empty) (.node 20225565360 (.leaf 20219696640) .empty)) (.node 20408147760 (.node 20352720960 (.leaf 20295278640) .empty) (.node 20452489200 (.leaf 20432023920) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 20685281760 (.node 20602141560 (.node 20571510960 (.leaf 20506908240) .empty) (.node 20640940320 (.leaf 20611095120) .empty)) (.node 20818306080 (.node 20718537840 (.leaf 20691150480) .empty) (.leaf 20873732880)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 20485745280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 20041323120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 21184122960 (.node 20951330400 (.node 20937636720 (.leaf 20918074320) .empty) (.node 21067726680 (.leaf 20972493360) .empty)) (.node 21339318000 (.node 21283891200 (.leaf 21261720480) .empty) (.node 21383659440 (.leaf 21363194160) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 21727305600 (.node 21533311800 (.node 21438078480 (.leaf 21416915520) .empty) (.node 21649708080 (.leaf 21576194640) .empty)) (.node 21828779280 (.node 21804903120 (.leaf 21749476320) .empty) (.leaf 21849244560)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 21403221840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 22192890720 (.node 21998896920 (.node 21903663600 (.leaf 21882500640) .empty) (.node 22115293200 (.leaf 22041779760) .empty)) (.node 22294364400 (.node 22270488240 (.leaf 22215061440) .empty) (.node 22334392080 (.leaf 22314829680) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 22759949520 (.node 22580878320 (.node 22464482040 (.leaf 22369248720) .empty) (.node 22736073360 (.leaf 22680646560) .empty)) (.node 23046463440 (.node 22834833840 (.leaf 22813670880) .empty) (.leaf 23279256000)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 22348085760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 21868806960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 20897609040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 19166587440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 6607727280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 12 1 5819814000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (12 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 7449361920 =
      [0, 1629547920, 1629547920, 2793510720, 3491888400, 3491888400, 3491888400, 9311702400, 9311702400, 12105213120, 12803590800, 13967553600, 13967553600, 16761064320, 16761064320, 17692234560, 20252952720, 20252952720, 22348085760, 25839974160, 25839974160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 12 1 7449361920 = 5819814000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 12 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 12 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 12 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 12 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 12 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 12 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 12 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 12 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 12 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 12 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 12 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 12 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 12 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 12 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 12 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 12 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 12 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 12 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 12 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 12 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 12 1 20 phases = true := by
  decide +kernel

theorem exactSample_12_1 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5819814000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 12 1 (by decide) 5819814000 7449361920 phases ?_ phasesBound witnessGap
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
