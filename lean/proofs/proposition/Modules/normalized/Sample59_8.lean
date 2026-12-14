import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 814773960 (.node 631865520 (.node 232792560 (.node 133024320 (.leaf 35814240) .empty) (.leaf 543182640)) (.node 759638880 (.leaf 657296640) (.leaf 761866560))) (.node 1241560320 (.node 1086365280 (.node 931170240 (.leaf 905304400) .empty) (.leaf 1130706720)) (.node 1396755360 (.leaf 1287205920) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3084501420 (.node 2586584000 (.node 2269727460 (.node 2073970080 (.leaf 1995364800) .empty) (.leaf 2542811040)) (.node 2860022880 (.leaf 2793510720) (.leaf 2948705760))) (.node 3358864080 (.node 3259095840 (.leaf 3151653120) (.leaf 3310827520)) (.node 3760495200 (.leaf 3386073600) (.leaf 3857705280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1949637690 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4855387680 (.node 4539454920 (.node 4356546480 (.node 4267863600 (.leaf 4263779520) .empty) (.leaf 4486547520)) (.node 4655851200 (.leaf 4629985360) (.leaf 4811046240))) (.node 5121436320 (.node 5011886880 (.leaf 4966241280) (.leaf 5082637560)) (.node 5641796160 (.leaf 5354228880) (.leaf 5674318650))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6584703840 (.node 6311264960 (.node 6267492000 (.leaf 5798651040) .empty) (.leaf 6518191680)) (.node 6809182380 (.leaf 6673386720) (.leaf 6876334080))) (.node 7582386240 (.node 7110754560 (.leaf 7035508480) (.leaf 7485176160)) (.node 7988460480 (.leaf 7682154480) (.leaf 7992544560))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5720045760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8846117280 (.node 8580068640 (.node 8422858080 (.node 8380532160 (.leaf 8264135880) .empty) (.leaf 8535727200)) (.node 8736567840 (.leaf 8690922240) (.leaf 8807318520))) (.node 9523332000 (.node 9398999610 (.node 9366477120 (.leaf 9078909840) .empty) (.leaf 9444726720)) (.node 10035945920 (.leaf 9992172960) (.leaf 10242872640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11406835440 (.node 10760189440 (.node 10601015040 (.node 10533863340 (.leaf 10442409120) .empty) (.leaf 10708457760)) (.node 10835435520 (.leaf 10824854040) (.leaf 11307067200))) (.node 11988816840 (.node 11717225520 (.leaf 11492601120) (.leaf 11805908400)) (.node 12147539040 (.leaf 12105213120) (.leaf 12260408160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10398067680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13716853920 (.node 13108011840 (.node 12803590800 (.node 12531999480 (.leaf 12441469040) .empty) (.leaf 13091158080)) (.node 13169407680 (.leaf 13123680570) (.leaf 13248012960))) (.node 14122748640 (.node 13760626880 (.leaf 13721067360) (.leaf 13967553600)) (.node 14258544300 (.leaf 14167090080) (.leaf 14325696000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15829894080 (.node 15217282080 (.node 15031748160 (.node 14560116480 (.leaf 14484870400) .empty) (.leaf 15131516400)) (.node 15530589360 (.leaf 15393408030) (.leaf 15713497800))) (.node 16166150000 (.node 15985089120 (.leaf 15872220000) (.leaf 16029430560)) (.node 16528271760 (.leaf 16256680440) (.leaf 16815839040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14433138720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12304749600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8081227440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17891771040 (.node 17445748320 (.node 17226649440 (.node 17027112960 (.leaf 16972693920) .empty) (.leaf 17441534880)) (.node 17692234560 (.leaf 17537039520) (.leaf 17847429600))) (.node 18284797440 (.node 18157819680 (.node 18050376960 (.leaf 17983225260) .empty) (.leaf 18209551360)) (.node 18721422720 (.leaf 18571673120) (.leaf 18756429120))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19981361400 (.node 19596900960 (.node 19438178760 (.node 19255270320 (.leaf 19118088990) .empty) (.leaf 19554575040)) (.node 19754111520 (.leaf 19709770080) (.leaf 19890830960))) (.node 20751793920 (.node 20252952720 (.leaf 20071891840) (.leaf 20557373760)) (.node 20951330400 (.leaf 20909004480) (.leaf 21166215840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18856197360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22296354080 (.node 21707906220 (.node 21572110560 (.node 21416915520 (.leaf 21261720480) .empty) (.leaf 21616452000)) (.node 21934232320 (.leaf 21800338560) (.leaf 22009478400))) (.node 22658475840 (.node 22481110080 (.leaf 22446103680) (.leaf 22580878320)) (.node 22979951280 (.leaf 22842769950) (.leaf 23162859720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24476474880 (.node 23706042360 (.node 23478792480 (.node 23434451040 (.leaf 23321581920) .empty) (.leaf 23673212640)) (.node 23977633680 (.leaf 23796572800) (.leaf 24282054720))) (.node 24890896800 (.node 24633685440 (.leaf 24559615080) (.leaf 24676011360)) (.node 24986401440 (.leaf 24895110240) (.leaf 25141596480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23279256000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21170429280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26247361140 (.node 25734159360 (.node 25525019520 (.node 25432587180 (.leaf 25341132960) .empty) (.leaf 25658913280)) (.node 26021035040 (.leaf 25950244320) (.leaf 26205791040))) (.node 26693546880 (.node 26538351840 (.leaf 26383156800) (.leaf 26567450910)) (.node 27003936960 (.leaf 26887540680) (.leaf 27046262880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28245497280 (.node 27702314640 (.node 27430723320 (.node 27397893600 (.leaf 27203473440) .empty) (.leaf 27521253760)) (.node 28006735680 (.leaf 27973905960) (.leaf 28201155840))) (.node 28711082400 (.node 28400692320 (.leaf 28358366400) (.leaf 28615577760)) (.node 29021472480 (.leaf 28866277440) (.leaf 29065813920))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27159132000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30107837760 (.node 29745716000 (.node 29458840320 (.node 29383594240 (.leaf 29249700480) .empty) (.leaf 29674925280)) (.node 29972042100 (.leaf 29879609760) (.leaf 30063496320))) (.node 30728617920 (.node 30292131870 (.leaf 30263032800) (.leaf 30418227840)) (.node 30883812960 (.leaf 30770943840) (.leaf 30928154400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 63718649280 (.node 63319576320 (.node 63192598560 (.node 31426995600 (.leaf 31155404280) .empty) (.leaf 63219808080)) (.node 63494170740 (.leaf 63427019040) (.leaf 63629966400))) (.node 64354209920 (.node 63992088160 (.leaf 63785161440) (.leaf 64308944700)) (.node 64583307360 (.leaf 64504702080) (.leaf 64629034470))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31122574560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29157268140 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25296791520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16832692800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 65763898200 (.node 65447965440 (.node 65291466240 (.node 65181916800 (.leaf 64949124240) .empty) (.leaf 65337111840)) (.node 65647501920 (.leaf 65492306880) (.leaf 65673367760))) (.node 65934015840 (.node 65854428640 (.node 65819033280 (.leaf 65816805600) .empty) (.leaf 65921375520)) (.node 66345879600 (.leaf 66035489520) (.leaf 66445647840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 67443330240 (.node 67044257280 (.node 66917279520 (.node 66898761930 (.leaf 66578672160) .empty) (.leaf 66944489040)) (.node 67218851700 (.leaf 67151700000) (.leaf 67354647360))) (.node 68078890880 (.node 67742634960 (.leaf 67716769120) (.leaf 68033625660)) (.node 68307988320 (.leaf 68229383040) (.leaf 68441012640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 66542857920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 69646056480 (.node 69372182880 (.node 69305670720 (.node 69216987840 (.leaf 69061792800) .empty) (.leaf 69323173920)) (.node 69541486560 (.leaf 69488579160) (.leaf 69579109600))) (.node 70170328800 (.node 69760170480 (.leaf 69658696800) (.leaf 70070560560)) (.node 70275965760 (.leaf 70267538880) (.leaf 70303353120))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 71467315920 (.node 70943532660 (.node 70853590080 (.node 70768938240 (.leaf 70669170000) .empty) (.leaf 70876380960)) (.node 71168011200 (.leaf 71079328320) (.leaf 71441450080))) (.node 72032669280 (.node 71803571840 (.leaf 71758306620) (.leaf 71954064000)) (.node 72476083680 (.leaf 72165693600) (.leaf 72631278720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 70623442890 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 68906597760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 73383377760 (.node 73213260120 (.node 73047854880 (.node 73030351680 (.leaf 72941668800) .empty) (.leaf 73096863840)) (.node 73303790560 (.leaf 73266167520) (.leaf 73370737440))) (.node 73992219840 (.node 73795241520 (.node 73756442760 (.leaf 73484851440) .empty) (.leaf 73895009760)) (.node 74028034080 (.leaf 74000646720) (.leaf 74348123850))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 75678744960 (.node 75166131040 (.node 74804009280 (.node 74578271040 (.leaf 74493619200) .empty) (.leaf 74892692160)) (.node 75482987580 (.leaf 75191996880) (.leaf 75528252800))) (.node 76499216640 (.node 76200764640 (.leaf 75890374560) (.leaf 76355959680)) (.node 76666349760 (.leaf 76551995520) (.leaf 76755032640))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 74393850960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77752715040 (.node 77519922480 (.node 77209532400 (.node 77108058720 (.leaf 76990848480) .empty) (.leaf 77481123720)) (.node 77716900800 (.leaf 77619690720) (.leaf 77725327680))) (.node 78302952000 (.node 78118531920 (.leaf 78072804810) (.leaf 78218300160)) (.node 78528690240 (.leaf 78355236960) (.leaf 78617373120))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 80080640640 (.node 79403425920 (.node 79207668540 (.node 79116214320 (.leaf 78916677840) .empty) (.leaf 79252933760)) (.node 79615055520 (.leaf 79498659240) (.leaf 79925445600))) (.node 80479713600 (.node 80276676480 (.leaf 80223897600) (.leaf 80391030720)) (.node 80715529440 (.leaf 80662622040) (.leaf 80832739680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 78890812000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 76937941080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 72786473760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 81843212880 (.node 81450008640 (.node 81344371680 (.node 81205804680 (.leaf 81115274240) .empty) (.leaf 81441581760)) (.node 81632591040 (.leaf 81477396000) (.leaf 81797485770))) (.node 82342054080 (.node 82079917920 (.node 82027632960 (.leaf 81942981120) .empty) (.leaf 82253371200)) (.node 82641358800 (.leaf 82615492960) (.leaf 82840895280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 84387303000 (.node 83805321600 (.node 83650126560 (.node 83339736480 (.leaf 82977614720) .empty) (.leaf 83780817120)) (.node 84067213230 (.leaf 83948578560) (.leaf 84204394560))) (.node 84839955200 (.node 84557420640 (.leaf 84440210400) (.leaf 84658894320)) (.node 85069052640 (.leaf 84930485640) (.leaf 85202076960))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82932349500 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86565576240 (.node 86066735040 (.node 85804598880 (.node 85752313920 (.leaf 85667662080) .empty) (.leaf 85978052160)) (.node 86366039760 (.leaf 86340173920) (.leaf 86434508160))) (.node 87374807520 (.node 86702295680 (.leaf 86657030460) (.leaf 87064417440)) (.node 87530002560 (.leaf 87505498080) (.leaf 87673259520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 88926757920 (.node 88383575280 (.node 88164891360 (.node 88111983960 (.leaf 87929075520) .empty) (.leaf 88282101600)) (.node 88655166600 (.leaf 88564636160) (.leaf 88745697040))) (.node 89529279840 (.node 89392343040 (.leaf 89081952960) (.leaf 89476994880)) (.node 90064854880 (.leaf 89791416000) (.leaf 90090720720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 87791894190 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85357272000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91516575150 (.node 91009638720 (.node 90426976640 (.node 90381711420 (.leaf 90290257200) .empty) (.leaf 90789098400)) (.node 91254683520 (.leaf 91099488480) (.leaf 91397940480))) (.node 92006782560 (.node 91836664920 (.leaf 91653756480) (.leaf 91889572320)) (.node 92379847560 (.leaf 92108256240) (.leaf 92470378000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 94106392380 (.node 93516096960 (.node 93201675840 (.node 93117024000 (.leaf 92806633920) .empty) (.leaf 93233420280)) (.node 93883870080 (.leaf 93815401680) (.leaf 94014938160))) (.node 94875901120 (.node 94513779360 (.leaf 94151657600) (.leaf 94734319680)) (.node 95122621440 (.leaf 94921166340) (.leaf 95212157040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92651438880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96647711160 (.node 96104528520 (.node 95825882880 (.node 95561345880 (.leaf 95511461760) .empty) (.leaf 95832937200)) (.node 96376119840 (.leaf 96195058960) (.leaf 96531314880))) (.node 97240777920 (.node 96919302480 (.leaf 96841704960) (.leaf 96926356800)) (.node 97608551040 (.leaf 97540082640) (.leaf 97629618240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 98965937070 (.node 98645847300 (.node 98238460320 (.node 97876338560 (.leaf 97831073340) .empty) (.leaf 98600582080)) (.node 98847302400 (.leaf 98737301520) (.leaf 98936838000))) (.node 99635215680 (.node 99550563840 (.leaf 99236142720) (.leaf 99557618160)) (.node 99945605760 (.leaf 99829209480) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 97739619120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95241256110 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90159189120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 80934213360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 64716331680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 8 29797447680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 23977633680 =
      [0, 11639628000, 11639628000, 15597101520, 15597101520, 45394549200, 45394549200, 48653645040, 60293273040, 60293273040, 63785161440, 63785161440, 81942981120, 101031971040, 101031971040, 108248540400, 108248540400, 111507636240, 123380056800, 123380056800, 130829418720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 8 23977633680 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 8 20 phases = true := by
  decide +kernel

theorem exactSample_59_8 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 8 (by decide) 29797447680 23977633680 phases ?_ phasesBound witnessGap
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
