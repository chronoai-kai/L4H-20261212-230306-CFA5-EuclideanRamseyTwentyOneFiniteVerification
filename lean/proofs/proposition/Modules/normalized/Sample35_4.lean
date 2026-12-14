import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 310390080 (.node 155195040 (.leaf 0) (.leaf 232792560)) (.node 413853440 (.leaf 378287910) (.leaf 429770880))) (.node 756575820 (.node 672511840 (.leaf 543182640) (.leaf 698377680)) (.node 846518400 (.leaf 804192480) (.leaf 872972100))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1862340480 (.node 1396755360 (.node 1110241440 (.leaf 1086365280) (.leaf 1345023680)) (.node 1745944200 (.leaf 1478917440) (.leaf 1790712000))) (.node 2146864720 (.node 2017535520 (.leaf 1886844960) (.leaf 2095133040)) (.node 2276193920 (.leaf 2172730560) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 931170240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2735312580 (.node 2618916300 (.node 2547024480 (.leaf 2405523120) (.leaf 2560718160)) (.node 2666532960 (.leaf 2624207040) (.leaf 2708858880))) (.node 3113600490 (.node 2948705760 (.leaf 2793510720) (.leaf 2972581920)) (.node 3341257920 (.leaf 3259095840) (.leaf 3608284680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4190266080 (.node 3957473520 (.node 3749185440 (.leaf 3724680960) (.leaf 3879876000)) (.node 4035071040 (.leaf 4009205200) (.leaf 4138534400))) (.node 4481256780 (.node 4409364960 (.leaf 4267863600) (.leaf 4423058640)) (.node 4528873440 (.leaf 4486547520) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3653052480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2327925600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5470625160 (.node 4888643760 (.node 4811046240 (.leaf 4655851200) (.leaf 4834922400)) (.node 5121436320 (.leaf 4975940970) (.leaf 5354228880))) (.node 5819814000 (.node 5587021440 (.leaf 5515392960) (.leaf 5742216480)) (.node 5897411520 (.leaf 5871545680) (.leaf 6000874880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6518191680 (.node 6271705440 (.node 6175128960 (.leaf 6130204080) (.leaf 6195863520)) (.node 6348888000 (.leaf 6343597260) (.leaf 6391213920))) (.node 6838281450 (.node 6697262880 (.leaf 6673386720) (.leaf 6750984240)) (.node 7216569360 (.leaf 6983776800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6052606560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7863215360 (.node 7449361920 (.node 7345898560 (.leaf 7339812480) (.leaf 7377733440)) (.node 7682154480 (.leaf 7604556960) (.leaf 7759752000))) (.node 8037469440 (.node 7914947040 (.leaf 7876148280) (.leaf 7992544560)) (.node 8134045920 (.leaf 8058204000) (.leaf 8205937740))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9202152960 (.node 8613324720 (.node 8380532160 (.leaf 8253554400) (.leaf 8535727200)) (.node 9078909840 (.leaf 8700621930) (.leaf 9195306120))) (.node 9466897440 (.node 9240073920 (.leaf 9208239040) (.leaf 9311702400)) (.node 9725555840 (.leaf 9544494960) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8211228480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7332965640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4571199360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10242872640 (.node 10031243040 (.node 9893683800 (.leaf 9777287520) (.leaf 9920544480)) (.node 10073568960 (.leaf 10068278220) (.leaf 10115894880))) (.node 10562962410 (.node 10463412960 (.leaf 10398067680) (.leaf 10475665200)) (.node 10941250320 (.leaf 10708457760) (.leaf 11057646600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11639628000 (.node 11199908720 (.node 11102414400 (.leaf 11070579520) (.leaf 11174042880)) (.node 11406835440 (.leaf 11329237920) (.leaf 11600829240))) (.node 11935909440 (.node 11893583520 (.leaf 11782884960) (.leaf 11930618700)) (.node 12105213120 (.leaf 11978235360) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11064493440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12926833920 (.node 12463355520 (.node 12325753440 (.leaf 12260408160) (.leaf 12338005680)) (.node 12803590800 (.leaf 12570798240) (.leaf 12919987080))) (.node 13062249200 (.node 12964754880 (.leaf 12932920000) (.leaf 13036383360)) (.node 13269175920 (.leaf 13191578400) (.leaf 13298274990))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14122748640 (.node 13792959180 (.node 13645225440 (.leaf 13501968480) (.leaf 13755924000)) (.node 13967553600 (.leaf 13798249920) (.leaf 13994940960))) (.node 14665931280 (.node 14325696000 (.leaf 14200346160) (.leaf 14433138720)) (.node 14751696960 (.leaf 14743528800) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13463169720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12132600480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15364308960 (.node 15053918880 (.node 14898723840 (.leaf 14795260480) (.leaf 14924589680)) (.node 15160615470 (.leaf 15131516400) (.leaf 15325510200))) (.node 15660590400 (.node 15618264480 (.leaf 15507565920) (.leaf 15655299660)) (.node 15829894080 (.leaf 15726430720) (.leaf 15857281440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 16644668040 (.node 16398942560 (.node 16188036480 (.leaf 16062686640) (.leaf 16295479200)) (.node 16605869280 (.leaf 16528271760) (.leaf 16614037440))) (.node 16925388480 (.node 16761064320 (.leaf 16657600960) (.leaf 16916259360)) (.node 17187850680 (.leaf 17022955950) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 15985089120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 17719621920 (.node 17517640140 (.node 17438279040 (.leaf 17369906400) (.leaf 17480604960)) (.node 17588771200 (.leaf 17522930880) (.leaf 17692234560))) (.node 18157819680 (.node 18041423400 (.leaf 17847429600) (.leaf 18050376960)) (.node 18390612240 (.leaf 18261283040) (.leaf 18468209760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 19088989920 (.node 18787728960 (.node 18730847520 (.leaf 18623404800) (.leaf 18778599840)) (.node 19039980960 (.leaf 18885296430) (.leaf 19050191160))) (.node 19379980620 (.node 19300619520 (.leaf 19232246880) (.leaf 19342945440)) (.node 19451111680 (.leaf 19385271360) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 18519941440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17226649440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14782327560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9738488760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 20330550240 (.node 20020160160 (.node 19864965120 (.leaf 19709770080) (.leaf 19912717440)) (.node 20175355200 (.leaf 20123623520) (.leaf 20252952720))) (.node 20640940320 (.node 20485745280 (.leaf 20382281920) (.leaf 20593188000)) (.node 20747636910 (.leaf 20650069440) (.leaf 20902321440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 21572110560 (.node 21205285920 (.node 21125924820 (.leaf 20951330400) (.leaf 21162960000)) (.node 21416915520 (.leaf 21242321100) (.leaf 21455714280))) (.node 21882500640 (.node 21727305600 (.leaf 21718176480) (.leaf 21775057920)) (.node 22037695680 (.leaf 21985964000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 20912531640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 45006561600 (.node 44696171520 (.node 44346982680 (.leaf 44302214880) (.leaf 44614009440)) (.node 44769684960 (.leaf 44747903200) (.leaf 44982685440))) (.node 45288734400 (.node 45219954780 (.leaf 45161756640) (.leaf 45246408480)) (.node 45420415040 (.leaf 45394549200) (.leaf 45549744240))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 46092926880 (.node 45714638970 (.node 45679073440 (.leaf 45663156000) (.leaf 45682116480)) (.node 45860134320 (.leaf 45782536800) (.leaf 45937731840))) (.node 46610243680 (.node 46476349920 (.leaf 46209323160) (.leaf 46558512000)) (.node 46845025920 (.leaf 46632025440) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 45627341760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22115293200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 47334487200 (.node 47108748960 (.node 47066423040 (.leaf 47024097120) (.leaf 47082295260)) (.node 47256889680 (.leaf 47151074880) (.leaf 47282755520))) (.node 47541413920 (.node 47489682240 (.leaf 47412084720) (.leaf 47525496480)) (.node 47576979450 (.leaf 47544456960) (.leaf 47722474800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48928763520 (.node 48614846280 (.node 48071663640 (.leaf 47955267360) (.leaf 48420852480)) (.node 48731242560 (.leaf 48707366400) (.leaf 48886437600))) (.node 49057968960 (.node 48971089440 (.leaf 48944635740) (.leaf 49013415360)) (.node 49145096000 (.leaf 49119230160) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47800072320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49817607840 (.node 49403754400 (.node 49352022720 (.leaf 49274425200) (.leaf 49387836960)) (.node 49439319930 (.leaf 49406797440) (.leaf 49662412800))) (.node 50474904480 (.node 50068307520 (.leaf 49934004120) (.leaf 50283192960)) (.node 50569706880 (.leaf 50477186760) (.leaf 50632381800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 51136765680 (.node 50920309440 (.node 50806976220 (.leaf 50791104000) (.leaf 50833429920)) (.node 51007436480 (.leaf 50981570640) (.leaf 51059168160))) (.node 51269137920 (.node 51250177440 (.leaf 51214363200) (.leaf 51266094880)) (.node 51447155760 (.leaf 51301660410) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 50748778080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49196827680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 46868902080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 52611118560 (.node 51938606720 (.node 51796344600 (.leaf 51679948320) (.leaf 51930648000)) (.node 52337244960 (.leaf 52145533440) (.leaf 52339527240))) (.node 52766313600 (.node 52669316700 (.leaf 52653444480) (.leaf 52695770400)) (.node 52869776960 (.leaf 52843911120) (.leaf 52921508640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 53792988480 (.node 53309496240 (.node 53112517920 (.leaf 53076703680) (.leaf 53128435360)) (.node 53542288800 (.leaf 53346252960) (.leaf 53658685080))) (.node 54199585440 (.node 54007873920 (.leaf 53800947200) (.leaf 54036972990)) (.node 54473459040 (.leaf 54201867720) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52999106160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54939044160 (.node 54706251600 (.node 54558110880 (.leaf 54531657180) (.leaf 54628654080)) (.node 54783849120 (.leaf 54732117440) (.leaf 54861446640))) (.node 55208593440 (.node 54990775840 (.leaf 54974858400) (.leaf 55171836720)) (.node 55404629280 (.leaf 55267692480) (.leaf 55521025560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 56393997660 (.node 56061925920 (.node 55870214400 (.leaf 55663287680) (.leaf 55899313470)) (.node 56335799520 (.leaf 56064208200) (.leaf 56378125440))) (.node 56568592080 (.node 56465128720 (.leaf 56420451360) (.leaf 56490994560)) (.node 56646189600 (.leaf 56594457920) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55655328960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 54515784960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 57634536960 (.node 57130032960 (.node 56837198880 (.leaf 56801384640) (.leaf 57034177200)) (.node 57383366040 (.leaf 57266969760) (.leaf 57517669440))) (.node 58198140000 (.node 57761653950 (.leaf 57732554880) (.leaf 57926548680)) (.node 58256338140 (.leaf 58240465920) (.leaf 58327469200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 59129310240 (.node 58663725120 (.node 58456798400 (.leaf 58430932560) (.leaf 58586127600)) (.node 58896517680 (.leaf 58780121400) (.leaf 58992373440))) (.node 59623994430 (.node 59496877440 (.leaf 59380009920) (.leaf 59594895360)) (.node 60060480480 (.leaf 59788889160) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 58353335040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 60758858160 (.node 60293273040 (.node 60189809680 (.leaf 60118678620) (.leaf 60215675520)) (.node 60448468080 (.leaf 60319138880) (.leaf 60526065600))) (.node 61457235840 (.node 60991650720 (.leaf 60854713920) (.leaf 61242350400)) (.node 61651229640 (.leaf 61486334910) (.leaf 61664162560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 62181479360 (.node 61965146880 (.node 61880495040 (.leaf 61864622820) (.leaf 61922820960)) (.node 62078016000 (.leaf 61981019100) (.leaf 62155613520))) (.node 62603291520 (.node 62310808560 (.leaf 62194412280) (.leaf 62388406080)) (.node 62853991200 (.leaf 62621198640) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 61690028400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 60102806400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56723787120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 51524753280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 19554575040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 35 4 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 16528271760 =
      [0, 465585120, 1629547920, 1629547920, 20252952720, 20252952720, 23512048560, 30263032800, 30263032800, 31426995600, 31426995600, 35151676560, 44696171520, 52611118560, 52611118560, 57034177200, 64017954000, 67509842400, 67509842400, 74959204320, 74959204320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 4 16528271760 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 35 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 35 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 35 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 35 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 35 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 35 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 35 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 35 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 35 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 35 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 35 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 35 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 35 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 35 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 35 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 35 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 35 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 35 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 35 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 35 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 35 4 20 phases = true := by
  decide +kernel

theorem exactSample_35_4 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 35 4 (by decide) 18623404800 16528271760 phases ?_ phasesBound witnessGap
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
