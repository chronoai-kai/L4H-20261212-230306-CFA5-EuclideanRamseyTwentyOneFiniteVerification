import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1338557220 (.node 752099040 (.node 494684190 (.node 465585120 (.leaf 0) .empty) (.leaf 665121600)) (.node 931170240 (.leaf 804192480) (.leaf 1241560320))) (.node 1693036800 (.node 1551950400 (.leaf 1396755360) (.leaf 1687746060)) (.node 2194901280 (.leaf 1719083520) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3142699560 (.node 2693742480 (.node 2560718160 (.leaf 2527462080) (.leaf 2686068000)) (.node 2860022880 (.leaf 2793510720) (.leaf 3026303280))) (.node 3491888400 (.node 3336693360 (.leaf 3259095840) (.leaf 3375492120)) (.node 3642518880 (.leaf 3640029120) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2361181680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5121436320 (.node 4528873440 (.node 4389802560 (.node 4219365150 (.leaf 4190266080) .empty) (.leaf 4476780000)) (.node 4966241280 (.leaf 4655851200) (.leaf 5063238180))) (.node 5919582240 (.node 5417717760 (.leaf 5276631360) (.leaf 5443764480)) (.node 6252143040 (.leaf 6052606560) (.leaf 6285399120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7100173080 (.node 6584703840 (.node 6418423440 (.leaf 6410748960) (.leaf 6518191680)) (.node 6867380520 (.leaf 6750984240) (.leaf 6983776800))) (.node 7723235520 (.node 7367199840 (.leaf 7216569360) (.leaf 7449361920)) (.node 7944046110 (.leaf 7914947040) (.leaf 8114483520))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6306562080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3998554560 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9168445440 (.node 8787919140 (.node 8447044320 (.node 8380532160 (.leaf 8253554400) .empty) (.leaf 8690922240)) (.node 9001312320 (.leaf 8846117280) (.leaf 9142398720))) (.node 10010080080 (.node 9777287520 (.leaf 9195306120) (.leaf 9976824000)) (.node 10143104400 (.leaf 10031243040) (.leaf 10242872640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11447916480 (.node 10708457760 (.node 10592061480 (.leaf 10475665200) (.leaf 10630860240)) (.node 10941250320 (.leaf 10824854040) (.leaf 10959157440))) (.node 11926141920 (.node 11803952160 (.leaf 11668727070) (.leaf 11839164480)) (.node 12105213120 (.leaf 11978235360) (.leaf 12171725280))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10309384800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13701504960 (.node 12867079680 (.node 12570798240 (.leaf 12512600100) (.leaf 12725993280)) (.node 13356473130 (.leaf 12893126400) (.leaf 13501968480))) (.node 13967553600 (.node 13755924000 (.leaf 13734761040) (.leaf 13867785360)) (.node 14200346160 (.leaf 14034065760) (.leaf 14316742440))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15650822880 (.node 14683838400 (.node 14433138720 (.leaf 14366626560) (.leaf 14549535000)) (.node 15364308960 (.leaf 15172597440) (.leaf 15528633120))) (.node 15985089120 (.node 15829894080 (.leaf 15702916320) (.leaf 15896406240)) (.node 16237281060 (.leaf 16140284160) (.leaf 16295479200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14355541200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12415603200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8201460960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17692234560 (.node 17426185920 (.node 17081154090 (.node 16761064320 (.leaf 16617807360) .empty) (.leaf 17226649440)) (.node 17480604960 (.leaf 17459442000) (.leaf 17592466320))) (.node 18041423400 (.node 17925027120 (.leaf 17758746720) (.leaf 18002624640)) (.node 18091307520 (.leaf 18080222160) (.leaf 18157819680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19621087200 (.node 19253314080 (.node 18408519360 (.leaf 18369449280) (.leaf 19088989920)) (.node 19554575040 (.leaf 19375503840) (.leaf 19609349760))) (.node 20020160160 (.node 19864965120 (.leaf 19709770080) (.leaf 19961962020)) (.node 20485745280 (.leaf 20316441600) (.leaf 20805835050))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18274215960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21727305600 (.node 21317147280 (.node 21184122960 (.leaf 21166215840) (.leaf 21205285920)) (.node 21483427680 (.leaf 21416915520) (.leaf 21649708080))) (.node 21998896920 (.node 21815988480 (.leaf 21766104360) (.leaf 21882500640)) (.node 22133200320 (.leaf 22094130240) (.leaf 22464482040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23589646080 (.node 23334030720 (.node 23100184800 (.leaf 22977995040) (.leaf 23279256000)) (.node 23345768160 (.leaf 23337454140) (.leaf 23434451040))) (.node 24210426240 (.node 23744841120 (.leaf 23686642980) (.leaf 24041122560)) (.node 24875547840 (.leaf 24530516010) (.leaf 24890896800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22813670880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21150866880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25723577880 (.node 25451986560 (.node 25257992760 (.node 25208108640 (.leaf 25141596480) .empty) (.leaf 25374389040)) (.node 25540669440 (.leaf 25490785320) (.leaf 25607181600))) (.node 26824865760 (.node 25857881280 (.leaf 25818811200) (.leaf 26538351840)) (.node 27058711680 (.leaf 27003936960) (.leaf 27062135100))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27935107200 (.node 27411323940 (.node 27314327040 (.leaf 27159132000) (.leaf 27403009920)) (.node 27469522080 (.leaf 27414747360) (.leaf 27765803520))) (.node 28866277440 (.node 28615577760 (.leaf 28255196970) (.leaf 28654647840)) (.node 28982673720 (.leaf 28932789600) (.leaf 29099070000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27070449120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 59062798080 (.node 58586127600 (.node 58430932560 (.leaf 58282791840) (.leaf 58547328840)) (.node 58663725120 (.leaf 58636337760) (.leaf 58896517680))) (.node 59362102800 (.node 59229078480 (.leaf 59129310240) (.leaf 59236752960)) (.node 59561639280 (.leaf 59395358880) (.leaf 59594895360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 60584263740 (.node 60229784160 (.node 60203737440 (.leaf 60060480480) (.leaf 60215675520)) (.node 60370870560 (.leaf 60235074900) (.leaf 60526065600))) (.node 61428136770 (.node 61118628480 (.leaf 60991650720) (.leaf 61257699360)) (.node 61922820960 (.leaf 61457235840) (.leaf 61994449440))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 59727919680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 58280302080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24929966880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16591760640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 62787479040 (.node 62310808560 (.node 62233211040 (.node 62155613520 (.leaf 62007472800) .empty) (.leaf 62272009800)) (.node 62388406080 (.leaf 62361018720) (.leaf 62621198640))) (.node 63115882830 (.node 62961433920 (.leaf 62853991200) (.leaf 63086783760)) (.node 63286320240 (.leaf 63120039840) (.leaf 63319576320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 64250746560 (.node 63940356480 (.node 63785161440 (.leaf 63552368880) (.leaf 63928418400)) (.node 63959755860 (.leaf 63954465120) (.leaf 64095551520))) (.node 65181916800 (.node 64843309440 (.leaf 64308944700) (.leaf 64982380320)) (.node 65647501920 (.leaf 65314941120) (.leaf 65719130400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 63452600640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 66620998080 (.node 66085699680 (.node 65957892000 (.leaf 65880294480) (.leaf 65996690760)) (.node 66441735360 (.leaf 66113087040) (.leaf 66578672160))) (.node 66844720800 (.node 66811464720 (.leaf 66686114880) (.leaf 66840563790)) (.node 67044257280 (.leaf 67011001200) (.leaf 67177281600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 68441012640 (.node 67684436820 (.node 67653099360 (.leaf 67509842400) (.leaf 67665037440)) (.node 67975427520 (.leaf 67820232480) (.leaf 68033625660))) (.node 69039622080 (.node 68707061280 (.leaf 68567990400) (.leaf 68906597760)) (.node 69443811360 (.leaf 69372182880) (.leaf 69456834720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 67277049840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 65732153760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 70410795840 (.node 69837768000 (.node 69721371720 (.node 69682572960 (.leaf 69604975440) .empty) (.leaf 69810380640)) (.node 70303353120 (.leaf 70166416320) (.leaf 70345679040))) (.node 70735682160 (.node 70565244750 (.leaf 70536145680) (.leaf 70569401760)) (.node 70901962560 (.leaf 70768938240) (.leaf 71001730800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 72631278720 (.node 71700108480 (.node 71409117780 (.leaf 71389718400) (.leaf 71544913440)) (.node 72201507840 (.leaf 72165693600) (.leaf 72292671360))) (.node 73181515680 (.node 73096863840 (.leaf 72764303040) (.leaf 73168492320)) (.node 73329656400 (.leaf 73213260120) (.leaf 73446052680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 71234523360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 74460363120 (.node 74247132960 (.node 74070360000 (.leaf 73891097280) (.leaf 74135476800)) (.node 74289925710 (.leaf 74260826640) (.leaf 74294082720))) (.node 74792923920 (.node 74626643520 (.leaf 74493619200) (.leaf 74726411760)) (.node 75114399360 (.leaf 74959204320) (.leaf 75133798740))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 76821544800 (.node 75926188800 (.node 75541185720 (.leaf 75424789440) (.leaf 75890374560)) (.node 76355959680 (.leaf 76017352320) (.leaf 76488984000))) (.node 76976739840 (.node 76906196640 (.leaf 76893173280) (.leaf 76937941080)) (.node 77170733640 (.leaf 77054337360) (.leaf 77287129920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 75269594400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 73562448960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 69488579160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 78451092720 (.node 78018763680 (.node 77971813920 (.node 77860157760 (.leaf 77795040960) .empty) (.leaf 78014606670)) (.node 78218300160 (.leaf 78185044080) (.leaf 78351324480))) (.node 78858479700 (.node 78683885280 (.leaf 78517604880) (.leaf 78839080320)) (.node 79149470400 (.leaf 78994275360) (.leaf 79615055520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 80701420800 (.node 80546225760 (.node 80080640640 (.leaf 79702352730) (.leaf 80213664960)) (.node 80630877600 (.leaf 80617854240) (.leaf 80662622040))) (.node 81519721920 (.node 80895414600 (.leaf 80779018320) (.leaf 81011810880)) (.node 81743444640 (.leaf 81696494880) (.leaf 81942981120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 79650869760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 82874151360 (.node 82408566240 (.node 82175773680 (.leaf 82076005440) (.leaf 82242285840)) (.node 82583160660 (.leaf 82563761280) (.leaf 82718956320))) (.node 83805321600 (.node 83375550720 (.leaf 83339736480) (.leaf 83427033690)) (.node 84270906720 (.leaf 83938345920) (.leaf 84342535200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85421175840 (.node 84503699280 (.node 84387303000 (.leaf 84355558560) (.leaf 84426101760)) (.node 84736491840 (.leaf 84620095560) (.leaf 85244402880))) (.node 85900454640 (.node 85777211520 (.leaf 85667662080) (.leaf 85800686400)) (.node 86133247200 (.leaf 85966966800) (.leaf 86288442240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 84348504240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 82052530560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 88067216160 (.node 87151714650 (.node 87064417440 (.node 86598832320 (.leaf 86443637280) .empty) (.leaf 87100231680)) (.node 87663026880 (.leaf 87530002560) (.leaf 87995587680))) (.node 88228380240 (.node 88080239520 (.leaf 88073185200) (.leaf 88111983960)) (.node 88461172800 (.leaf 88344776520) (.leaf 88810361640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89857928160 (.node 89625135600 (.node 89501892480 (.leaf 89392343040) (.leaf 89525367360)) (.node 89691647760 (.leaf 89683333740) (.leaf 89702733120))) (.node 90190488960 (.node 90032522580 (.leaf 90013123200) (.leaf 90090720720)) (.node 90746772480 (.leaf 90323513280) (.leaf 90824912640))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88969083840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 92185853760 (.node 91797866160 (.node 91603872360 (.leaf 91487476080) (.leaf 91720268640)) (.node 91953061200 (.leaf 91836664920) (.leaf 92069457480))) (.node 93226573440 (.node 92693764800 (.leaf 92615624640) (.leaf 93117024000)) (.node 93349816560 (.leaf 93250048320) (.leaf 93408014700))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94048194240 (.node 93748889520 (.node 93582609120 (.leaf 93427414080) (.leaf 93737804160)) (.node 93815401680 (.leaf 93757203540) (.leaf 93915169920))) (.node 94979364480 (.node 94549593600 (.leaf 94471453440) (.leaf 94601076570)) (.node 95328553320 (.leaf 95212157040) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 93416328720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90876395610 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 86307841620 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 77615778240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 62004983040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 8 28866277440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 18041423400 =
      [0, 698377680, 1862340480, 30728617920, 30728617920, 31426995600, 45860134320, 46092926880, 46442115720, 47838871080, 61806424680, 83921717880, 84852888120, 88461172800, 89159550480, 90090720720, 106502596200, 106968181320, 112787995320, 114184750680, 128617889400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 8 18041423400 = 28866277440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 8 20 phases = true := by
  decide +kernel

theorem exactSample_57_8 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 8 (by decide) 28866277440 18041423400 phases ?_ phasesBound witnessGap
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
